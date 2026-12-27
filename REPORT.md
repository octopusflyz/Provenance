# Provenance：面向 PAL 语言的多阶段程序分析工作台

## 1. 问题从哪里来：为什么需要 Provenance

### 1.1 一个具体的调试困境

先看一段很短的程序。它读一个输入 `seed`，再用 `assert` 写明两条规约：

```pal
fn main() {
    let x = input(seed);
    if (x > 5) {
        assert(x < 3, upper_guard_bug);
    } else {
        assert(x > 0, lower_guard_bug);
    }
}
```

如果只看代码，我们大概会觉得「只要输入是个正常数就没事」，但真正让人头疼的不是读懂这 9 行，而是回答下面四个问题：

1. **有没有某些输入一定不会出错？** 靠试几个数永远只能说明「这几个数没问题」，不能说明「所有数都没问题」。
2. **如果会出错，究竟该喂什么输入？** 比如上面 `upper_guard_bug` 那支，`x > 5` 时要求 `x < 3` 显然矛盾，但具体用哪个值复现？
3. **出错以后，问题出在哪一行？** 一个断言失败，可能是断言本身写错，也可能是前面某个赋值把变量算坏了；人眼很容易被无关分支带偏。
4. **复现输入里哪些值是多余的？** 如果一个失败用例要输入四个数，实际只靠第一个数就能触发，那剩下的三个只会干扰排查。

这四个问题分别对应「**证明 → 反例 → 定位 → 简化**」，是调试一个带规约的小程序时最真实的需求。现有工具往往只解决其中一环：测试框架只给「通过/失败」，静态检查器只报「可能有错」，调试器要人手动一步步走。把它们放在同一套表示上串起来，才是 Provenance 想做的事。

### 1.2 我自己的切入点：不信任单一视角

我此前做过一个较粗糙的 `spectra-localizer`，只做了基于覆盖频谱的错误定位（SBFL）。用它时有种很明显的挫败感：**它告诉你「第 6 行最可疑」，但说不出为什么，也给不出一个能复现的输入**。于是我开始思考一个问题：

> 如果静态分析和动态分析各自只看到真相的一半，能不能让它们互相补台？

这个想法决定了 Provenance 的设计取向，而不是反过来「把课程知识点凑齐」：

- **静态分析负责「保证」**：不运行程序就证明某些断言必然成立。区间抽象解释给出的是*保守*结论——它说 `proven` 时可以放心，说 `unknown` 时只是自己精度不够，并不代表程序有错。这种「宁可说不知道，也不乱打包票」的可靠性，是它值得信任的前提。
- **动态分析负责「证据」**：一旦静态分析说不准，符号执行就把路径条件交给 Z3 反推输入，`Cond ∧ ¬assert` 可满足就给出一个真实能复现的反例。反例是硬证据，不需要用户相信任何近似。
- **定位与最小化负责「把证据变成线索」**：反例只说明「坏了」，不说明「哪里坏了」。用 PDG 切片沿数据和控制依赖回溯，用 SBFL 对多个用例的覆盖做可疑度排序，再用 ddmin 把失败输入压到 1-minimal，才能把「我能复现」变成「我知道该看哪几行、最少要看哪些输入」。
- **精度本身也是需要诊断的对象**：我特意把指针分析做成可切换 `k=0 / k=1` 的上下文敏感版本。同一段代码在两种精度下给出不同别名结论，正好把「上下文不敏感导致的串流误报」直接摆出来给人看——分析工具不只是给答案，也应该能解释自己为什么给这个答案。

换句话说，本项目的设计初衷是**把「证明、反例、定位、简化」做成一条可以互相验证的诊断链**：静态结论可以被动态反例反驳，动态结果可以被静态切片解释，误报可以被更高精度配置消除。

### 1.3 工程上的两个取舍

为了让上面这条链真的跑通，而不是停在概念上，我做了两个有意识的取舍：

**第一，自己定义一门小语言 PAL，而不是去接 C/Java 的现成前端。** 真实语言的类型系统、指针算术、库函数和并发会让每个分析模块都退化成工程适配，课程项目里很难把算法本身做扎实。PAL 保留整数运算、分支/循环、函数、数组与堆对象、`input()` 和 `assert()`，去掉与程序分析主题无关的语法糖；每个 AST 节点带源码位置（`Span`），使 TAC、CFG、切片和报错都能追溯到源码行。小语言不是偷懒，而是让「从源码到诊断」的全链路可控、可测、可讲清楚。

**第二，全链路共用一套中间表示（TAC + CFG + 调用图）。** 前端只下降一次，后面的数据流、抽象解释、指针、SSA、符号执行、PDG 和 SBFL 都消费同一份 IR。这样各个分析结论之间才有共同坐标系：切片用的定值信息来自同一个 Reaching Definitions，符号执行用的堆抽象位置来自同一个指针分析，SSA 的 φ 插入用的支配边界来自同一个支配树。若每个分析各搞各的表示，就只是几个并列的小脚本，而不是一个工作台。

### 1.4 这个工具意在解决什么

面向带有 `assert` 规约的小型命令式程序，Provenance 的输入是一段 PAL 代码（以及可选的一组测试输入），输出是一份结构化诊断：哪些断言静态可证、哪些断言存在反例及具体取值、失败断言的数据/控制依赖切片、语句可疑度排名，以及 1-minimal 复现输入。它适合作为程序分析课程的实验平台：每个环节都能单独运行观察中间结果（例如区间加宽次数、SSA φ 位置、`k=0/1` 的别名集合差异），也适合端到端演示「证明—反例—定位—最小化」的完整工作流。

---

## 2. 语言 PAL 与程序表示

### 2.1 PAL 语法

PAL 是类 C 的整型命令式语言，包含：

- 整数/布尔常量、变量、一元 `-`/`!`，二元 `+ - * / % < <= > >= == != && ||`
- `let x = e;` / `x = e;`，以及堆对象 `new[size]`、字段 `x.f = e` / `e = x.f`、数组 `x[i] = e` / `e = x[i]`
- `if / else`、`while`、`break`、`return`
- `assert(cond, label);` 形式的可命名断言规约
- `input(name)` 声明一个符号输入（既可做符号执行，也可做具体测试）
- 函数与调用 `fn f(p, q) { ... }`，`f(a, b);`，`let r = f(a);`
- `#` 行注释

每个 AST 节点附 `Span(line, col, end_col)`，使 TAC 与错误诊断可追溯到源码行。

### 2.2 词法与语法分析（`pal/syntax.py`）

`tokenize()` 手写扫描器生成带位置的 Token；`Parser` 为递归下降解析器，按运算符优先级 `or → and → equality → relational → additive → multiplicative → unary → postfix → primary` 构造 AST。`flatten()` 将嵌套块展平，保留 `If`/`While` 结构。

### 2.3 三地址码 TAC（`pal/ir.py`）

`Lowerer` 将每个函数下降为线性 TAC 指令列表 `Instr(op, result, arg1, arg2, line, label, target, args, meta)`，**每条指令恰好一个操作符**。复杂表达式被拆成临时变量：

```
源码:  let y = x + 1;
TAC:   %c2 = const 1
       %t3 = + x, %c2
       y  = assign %t3
```

短路 `&&` / `||` 生成带 `if_false` / `if_true` 和标签的分支序列；堆读写生成 `field_load` / `field_store` / `array_load` / `array_store`；调用生成 `call target(args)`，`ret` 保留返回表达式。

### 2.4 CFG 基本块划分与标注边

严格按课堂三条 leader 规则：
1. 第一条指令是 leader；
2. 跳转目标（带 label 的指令）是 leader；
3. 跳转/分支/返回指令之后的下一条指令是 leader。

`build_cfg()` 建立块内指令列表和带标签的边：`true` / `false`（条件分支）、`uncond`（无条件跳转/顺序/返回/断言成功）。`assert` 成功时落到下一块，失败时连向虚拟出口，因此能继续检查后续断言；不可达块会被剪枝，避免污染支配与数据流结果。

### 2.5 支配树、支配边界与调用图

`compute_dominators()` 使用 Cooper–Harvey–Kennedy 迭代算法求 `dom[n]` 与 `idom[n]`，再按 Cytron 算法计算支配边界 `DF(n)`：

```
DF(n) = { y | ∃ p ∈ pred(y), n ∈ dom(p), n ∉ dom_strict(y) }
```

对循环示例，循环头出现在回边后继的 DF 中，为 SSA φ 函数插入提供依据。`ProgramIR` 同时构建调用图（callers / callees / call_sites）并支持 `reachable_from_main()` 与 Graphviz DOT 输出。

---

## 3. 过程内数据流分析与单调框架

### 3.1 通用工作表求解器

`dataflow.worklist()` 实现课堂单调框架：

\[
IN[v] = \bigsqcup_{p \in pred(v)} OUT[p], \qquad OUT[v] = f_v(IN[v])
\]

仅当 `OUT[v]` 变化时才把其后继加入工作表。安全性来自两个条件：(1) 转换函数 `f_v` 单调；(2) 合并操作 `⊔` 与抽象域偏序相容。有限高度 + 单调 ⇒ 最小不动点必然收敛。对于 `may` 分析取并集（上近似，不漏报）；对于 `must` 分析取交集（下近似，不误报肯定成立的结论）。

### 3.2 五大经典分析

| 分析 | 方向 | may/must | 抽象域 | ⊔ | 典型用途 |
|---|---|---|---|---|---|
| 符号分析 Sign | 前向 | may | `⊥ < {- ,0,+} < ⊤` | 符号格 join | 快速判断正负/零 |
| 可达定值 Reaching Defs | 前向 | may | 定值集合 `P(Def)` | ∪ | 定值-使用链、PDG 数据依赖 |
| 可用表达式 Available Exprs | 前向 | must | 表达式集合 `P(Expr)` | ∩ | 公共子表达式消除 |
| 活跃变量 Live Vars | 后向 | may | 变量集合 `P(Var)` | ∪ | 寄存器分配、SSA 剪枝 |
| 繁忙表达式 Very Busy | 后向 | must | 表达式集合 `P(Expr)` | ∩ | 循环不变代码外提 |

符号分析在分支边上对布尔条件变量做简单精化（`refine`）以抑制格高度损失；其余分析在 CFG 边上按标准 gen/kill 方程求解，并报告不动点迭代次数，便于教学观察收敛过程。

---

## 4. 抽象解释：区间域、加宽与变窄

### 4.1 伽罗瓦连接与区间域

具体语义为整数集 `ℤ`，抽象域为闭区间 `[lo, hi]`（`lo/hi ∈ ℤ ∪ {±∞}`，`lo > hi` 表示 `⊥`）：

\[
\alpha(S) = [\min S, \max S], \qquad \gamma([a,b]) = \{ n \in \mathbb{Z} \mid a \le n \le b \}
\]

抽象算术按区间端点运算，例如 `[a,b] + [c,d] = [a+c, b+d]`，`[a,b] * [c,d] = [\min(ac,ad,bc,bd), \max(...)]`。条件分支采用**反向条件精化**：根据比较指令 `t = (i < 10)` 在 true/false 边上用 `meet` 缩窄 `i` 与常量的区间，实现关系型信息的传播（否则纯区间域无法从 `i < 10` 推出循环不变式）。

### 4.2 加宽保障终止，变窄恢复精度

区间格高度无限，循环迭代可能不收敛。实现 Cousot & Cousot 加宽算子：

\[
[a,b] \nabla [c,d] = [\, c \ge a ? a : -\infty,\ \ d \le b ? b : +\infty\,]
\]

即下界若下降则跳到 `-∞`，上界若上升则跳到 `+∞`。为避免过早丢失精度，采用**延迟加宽**（前 `WIDEN_DELAY=2` 次仅 join，之后启用加宽）。到达不动点后再执行有限轮**变窄**（`NARROW_ROUNDS=6`）：

\[
[a,b] \Delta [c,d] = [\, a = -\infty ? c : \max(a,c),\ \ b = +\infty ? d : \min(b,d) \,]
\]

示例 `demos/01_loop_intervals.pal` 中 `while (i < 10) i = i + 1;` 触发 4 次加宽后收敛：

```
B1 IN : i[0, 10]
   OUT[false -> B3]: i[10, 10]     // 循环出口精确为 i = 10
   OUT[true  -> B2]: i[0, 9]
B3 IN : i[10, 10]
assert(loop_postcondition) @ line 9: proven (cond ∈ [1, 1])
assert(positive_counter)   @ line 10: proven (cond ∈ [1, 1])
```

对每条断言给出四类判定：`proven`（条件区间 ⊆ `[1,+∞]`）、`definitely fails`（⊆ `(-∞,0]`）、`unknown (may fail)`、`unreachable`（`⊥`）。这是可靠性（soundness）与实用性的平衡：不会把可能失败的断言误报为已证明。

---

## 5. 过程间分析与 Andersen 指针分析

### 5.1 Andersen 四类包含约束

`pal/pointer.py` 从 TAC 抽取并求解 4 类约束（Andersen, PLDI 1994）：

| 源码形式 | 约束 | 不动点传播规则 |
|---|---|---|
| `p = &x` / `p = new[..]` | `addr` | `obj(x) ∈ pts(p)` |
| `p = q` | `copy` | `pts(q) ⊆ pts(p)` |
| `p = q.f` / `p = q[i]` | `load` | `∀ o ∈ pts(q): pts(o.f) ⊆ pts(p)` |
| `p.f = v` / `p[i] = v` | `store` | `∀ o ∈ pts(p): pts(v) ⊆ pts(o.f)` |

堆对象抽象为 `obj(分配点)`，堆单元为**域敏感**的 `(obj(x).field)`（数组使用通配域 `*`）。求解器以单调包含规则反复迭代所有约束直到没有任何 `pts` 集合增长——因为集合有限且只增不减，必然到达最小不动点。store 边是动态的：只有当 `pts(base)` 发现新的抽象对象时才激活相应的 `pts(val) ⊆ pts(obj.field)`，避免流不敏感地过早引入别名。

### 5.2 过程间传播与 k-调用点上下文敏感

`InterproceduralPointerAnalysis` 为每个调用点建立实参→形参的 `copy` 约束，并将 `ret` 的值回传给调用结果变量，构造全程序统一约束系统。

- `k = 0`（上下文不敏感）：同一函数的所有调用共享一份形参。`demos/03_context_sensitivity.pal` 中 `set_first(a,b)` 与 `set_first(b,c)` 使 `pts(set_first:p) = {obj(a), obj(b)}`、`pts(set_first:q) = {obj(b), obj(c)}`，二者交于 `obj(b)`，产生虚假别名告警（课堂所谓“串流”）。
- `k = 1`（1-调用点敏感）：按调用点字符串克隆被调函数，`set_first<main@15>:p = {obj(a)}`、`set_first<main@15>:q = {obj(b)}` 等被严格分开，消除误报。

指针分析结果还被符号执行器用于解析堆对象句柄对应的抽象位置，实现**静态指针分析辅助动态符号执行**。

---

## 6. SSA 与稀疏分析

`pal/ssa.py` 实现 Cytron 等人的经典构造：

1. 收集每个原始变量的定义块集合；
2. 计算每个变量定义块的**迭代支配边界 DF⁺**，并用 `LiveVariables` 做**剪枝 SSA**（仅在变量 live-in 的 DF 块插入 φ）；
3. 按支配树先序遍历重命名：每个变量维护重命名栈，遇到定义/φ 就压入新版本 `v_k`，遇到使用则取栈顶；递归退出子节点时恢复栈。

在 `demos/01_loop_intervals.pal` 上得到：

```
B0:
  %c1_1 = const 0
  i_1 = assign %c1_1
B1:
  i_2 = φ(B0:i_1, B2:i_3)
  %t3_1 = < i_2, %c2_1
  if_false %t3_1, Lend3
B2:
  %c4_1 = const 1
  %t5_1 = + i_2, %c4_1
  i_3 = assign %t5_1
  goto Lhead1
  ...
```

每个变量恰有单一静态定义，因此数据流方程可在 SSA 图上做流非敏感（稀疏）传播而保持与原程序流敏感分析等价。

---

## 7. 约束求解与符号执行 / Concolic

### 7.1 Z3 符号执行（`SymbolicExecutor`）

状态定义为 `(符号存储, 调用栈, 路径条件 Cond, 覆盖轨迹)`：

- `input(name)` 生成新鲜 Z3 整型符号 `name#k`；
- 每个 TAC 算术/比较操作映射为 Z3 表达式；
- 遇到条件分支，分别将 `Cond ∧ c` 与 `Cond ∧ ¬c` 交给 Z3 判可满足；仅可行路径被复制探索（消除不可行路径）；
- 遇到 `assert(cond, label)`，查询 `Cond ∧ ¬cond`；若 `sat`，从 Z3 模型提取具体输入作为**反例**；
- 函数调用压入新栈帧，实参绑定到形参，`ret` 回填调用点结果；
- 堆字段的符号值通过指针分析得到的抽象对象集合索引。

在 `demos/02_buggy_guard.pal` 上，一次运行即找到反例：

```
[assertion failure] main line 8 (lower_guard_bug): counterexample {seed#0=0} | path: main:5
```

在 `demos/04_interprocedural_clamp.pal` 上探索全部 3 条路径，证明两条断言均不可违反（0 个 bug，complete）。

### 7.2 Concolic / EGT 具体值补救（`ConcolicTester`）

纯符号执行在非线性算术、复杂堆或求解超时时可能停滞。`ConcolicTester` 先用具体输入执行并记录**具体值 + 符号路径约束**，然后逐条取反路径分支并让 Z3 求解新输入；若求解失败（`unknown`/超时/不可解），则对当前种子做具体变异（EGT 思想），保证测试持续推进。对 `demos/02_buggy_guard.pal` 发现 `seed#0=6` 触发 `upper_guard_bug`，与纯符号执行互补。

---

## 8. 错误定位与测试

### 8.1 PDG 与程序切片

`build_pdg()` 在 TAC 节点上构造：
- **数据依赖**：由 `ReachingDefinitions` 求每个使用点的到达定值，仅当定义可达且定义了所用变量时连边；
- **控制依赖**：通过反向 CFG 的**后置支配（post-dominator）**与后向支配边界 PDF 求控制依赖边，能正确处理 `return` 提前退出。

`backward_slice(criterion)` 在 PDG 上反向可达，得到影响失败断言的全部语句。对 `demos/02_buggy_guard.pal`，失败断言所在切片过滤掉了无关分支。

### 8.2 基于频谱的错误定位 SBFL

`build_spectra()` 批量运行测试输入，记录语句覆盖矩阵和每条测试通过/失败；对每条语句统计四元组：

\[
aef = \#(\text{failed} \cap \text{hit}),\; anf = \#(\text{failed} \cap \neg\text{hit}),\,
aep = \#(\text{passed} \cap \text{hit}),\, anp = \#(\text{passed} \cap \neg\text{hit})
\]

并计算 Ochiai 与 Tarantula 可疑度排序：

\[
\text{Ochiai} = \frac{aef}{\sqrt{(aef+anf)(aef+aep)}}, \qquad
\text{Tarantula} = \frac{aef/(aef+anf)}{aef/(aef+anf) + aep/(aep+anp)}
\]

在 `demos/02_buggy_guard.pal` 上，Tarantula 将真正出错的分支断言 `line 6 (upper_guard_bug)` 排在首位（1.0000），Ochiai 将必经分支条件排在前列，为人工排查提供定位线索。

### 8.3 ddmin 差异调试最小化

`ddmin()` 实现 Zeller 的 `ddmin` 算法：把候选失败输入（或语句集合）二分切块，优先尝试保留单个块、否则保留去掉某块后的补集，若仍失败则缩小粒度或放大 `n`，直到得到 **1-minimal** 反例（删去任意单个元素即不再复现失败）。可用于把符号执行得到的具体输入进一步压缩为最小触发条件。

---

## 9. 工具使用与验证结果

### 9.1 命令行接口

```bash
pip install z3-solver
PYTHONPATH=src python3 -m pal.cli demo-suite
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --all
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --interval --sign --ssa
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --pointer 0   # 上下文不敏感
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --pointer 1   # 1-调用点敏感
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --symbolic --concolic
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --sbfl --inputs=-5,-4,-3,-2,-1,0,1,2,3
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --slice <TAC_IDX>
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --dot      # Graphviz CFG/调用图
PYTHONPATH=src python3 -m pal.cli analyze <file.pal> --json     # 结构化输出
PYTHONPATH=src python3 -m pal.ddmin_driver demos/02_buggy_guard.pal --seed=0,0,0,0
```

ddmin 会把失败输入 `[0, 0, 0, 0]` 压缩为 1-minimal 的 `[0]`，并显式验证删去任意元素即不再触发断言失败。

### 9.2 内置演示程序

| 文件 | 展示的分析组合 | 关键结果 |
|---|---|---|
| `demos/01_loop_intervals.pal` | TAC/CFG + 五大分析 + 区间加宽/变窄 + SSA | 2 条断言均 `proven`，4 次加宽 |
| `demos/02_buggy_guard.pal` | 符号执行 + Concolic + SBFL + PDG | 反例 `seed#0=0`、`seed#0=6`，Tarantula 排首位 |
| `demos/03_context_sensitivity.pal` | Andersen + k-调用点上下文敏感 | `k=0` 别名串流，`k=1` 分离 |
| `demos/04_interprocedural_clamp.pal` | 调用图 + 过程间符号执行 + 控制依赖 | 3 条路径完整探索，0 bug |
| `demos/05_symbolic_loop.pal` | 循环路径约束 + Z3 反例 | 反例 `k#0=-1` |

### 9.3 单元测试

`python3 -m unittest discover -s tests -v`：17 个测试全部通过，覆盖词法语法错误定位、TAC 单操作符、CFG 边标签、支配边界、五大分析终止性、区间加宽/变窄与断言判定、Andersen 四类约束、上下文敏感性、SSA φ 插入、符号执行反例与证明、Concolic 分支翻转、PDG 切片、SBFL 公式、ddmin 最小性。

---

## 10. 设计讨论：可靠性、局限与后续工作

**可靠性（Soundness）**：
- 数据流五大分析均满足单调性与安全合并；`may` 分析取并集不漏报，`must` 分析取交集不误报已确认事实。
- 区间抽象解释的转移函数与条件精化均为具体语义的上近似；加宽/变窄保持不动点为具体可达状态的超集，因此 `proven` 结论是可靠的（只要程序终止且输入为整数）；`unknown` 仅表示精度不足，不代表有错。
- 符号执行通过 Z3 判 `Cond ∧ ¬assert` 的可满足性，给出的反例都是**真实可复现**的；分支剪枝仅在 Z3 证明不可行时执行。

**当前局限**：
1. PAL 只支持整型与单字段对象，暂无字符串/浮点/异常；
2. 指针分析是按调用点字符串克隆的 k-敏感近似，尚未实现完整 k-CFA 调用字符串递归；
3. 符号执行对无界循环采用路径步数上限（`max_steps`），超限时标记 `INCOMPLETE`，避免非终止；
4. SBFL 使用断言失败作为 oracle，需用户提供输入集；可与 Concolic 自动生成输入联动。

**可扩展方向**：
- 将区间域替换为八边形域/多面体域以提升关系精度；
- 引入路径敏感的过程间摘要（function summaries）替代当前的调用点克隆；
- 用 CEGIS 循环把 SBFL 定位的可疑语句作为候选补丁，结合 Z3 迭代合成修复；
- 输出标准 SARIF 报告并接入 CI。

---

## 11. 回到设计初衷：这套组合到底带来了什么

回到第 1 节提出的四个问题，Provenance 给出的回答是：

| 问题 | 承担的分析 | 给出的答案 |
|---|---|---|
| 有没有输入一定不出错？ | 区间抽象解释（延迟加宽 + 变窄 + 条件精化） | `proven` / `definitely fails` / `unknown` / `unreachable` 四态判定，且 `proven` 是可靠的 |
| 出错时喂什么输入？ | Z3 符号执行 + Concolic/EGT 补救 | 由 `Cond ∧ ¬assert` 求解出的真实反例，例如 `{seed#0=0}` |
| 问题可能在哪几行？ | PDG 数据/控制依赖切片 + SBFL 可疑度排序 | 影响失败断言的语句子集，以及 Ochiai / Tarantula 排名 |
| 复现输入能再删吗？ | Zeller ddmin | 1-minimal 反例，删去任意元素即不再复现 |

更重要的是这些结论之间的**相互校验**：静态区间分析给出的 `unknown` 会促使符号执行去搜索反例；找到反例后，PDG 切片与 SBFL 把搜索范围从整个程序缩到少数可疑语句；指针分析在 `k=0` 下产生的别名串流，可以在 `k=1` 下被显式消除，从而让用户理解误报的来源。单个分析可能不准，但把它们放在同一套 IR 上彼此印证，诊断结论就比任何单一方法都更可用——这也是我从 `spectra-localizer` 走到 Provenance 的真正动因。

从课程学习角度看，本项目覆盖了程序表示、数据流单调框架、抽象解释、过程间与指针分析、SSA、约束求解与符号执行、错误定位与测试全部 8 个模块；但这些知识并非按列表逐项实现，而是围绕「一条可验证的诊断链」组织起来：IR 是公共语言，可靠性与精度是贯穿各环节的取舍标准。5 个内置示例与 17 个单元测试分别验证了这条链上的关键交接点（加宽收敛、上下文敏感消除串流、φ 插入、反例生成、切片与 1-minimal 约简），所有核心算法均自主实现，仅以 `z3-solver` 作为 SMT 后端。
