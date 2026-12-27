# Provenance：面向 PAL 语言的多阶段程序分析工作台

## 1. 问题提出（Proposal）

### 1.1 问题背景与待解决需求

以如下带有断言规约的小型命令式程序为例：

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

对该程序进行验证与排错时，需要回答四类彼此独立的问题：

1. **安全性证明**：断言在所有可达输入与状态下是否必然成立？有限次抽样测试只能证伪，不能给出全称保证。
2. **反例构造**：当规约可被违反时，需要一组具体的输入取值以稳定复现失败，而非仅得到「可能存在错误」的定性结论。
3. **故障定位**：断言失败仅标识了症状；需要确定哪些前驱语句在数据流或控制流上影响了该失败点，以缩小人工排查范围。
4. **输入约简**：当复现输入包含多个分量时，需要剔除与失败无关的取值，得到最小的触发条件，便于后续回归测试与缺陷报告。

上述需求对应「**证明 → 反例 → 定位 → 简化**」四个环节。常见工具通常只覆盖其中一环：测试框架输出通过/失败判定，静态检查器给出可能的告警，调试器依赖人工单步追踪。如何在一套统一的程序表示之上把四个环节组织为可相互印证的流程，是本项目试图解决的问题。

### 1.2 设计命题：静态与动态分析的互补

此前实现的 `spectra-localizer` 仅包含基于覆盖频谱的错误定位（SBFL）。其局限在于：能够给出「某行可疑度最高」的排序，却无法解释该可疑度成立的条件，也不能提供可复现的具体输入。由此引出本项目的核心命题：

> 静态分析与动态分析各自只覆盖程序语义的一个侧面；若将二者置于同一中间表示上，使静态结论可被动态证据检验、动态结果可被静态依赖结构解释，则诊断能力优于任何单一分析方法。

由此确立以下四项设计原则：

- **可靠性优先的静态保证**：区间抽象解释给出保守结论——判为 `proven` 的断言具有可靠性（soundness），判为 `unknown` 仅表示抽象域精度不足，而非存在缺陷。宁可保留不确定性，也不输出不可靠的证明。
- **以可复现证据验证不确定性**：对静态分析无法判定的断言，由符号执行将路径条件交由 Z3 求解 `Cond ∧ ¬assert`；若可满足，则模型即真实反例，不依赖任何近似假设。
- **由依赖结构把证据转化为线索**：反例只回答「是否失败」，不回答「何处出错」。借助 PDG 的数据/控制依赖切片与 SBFL 可疑度排序缩小考察范围，再以 ddmin 得到 1-minimal 复现输入。
- **将分析精度本身纳入可观察输出**：指针分析提供可切换的 `k=0 / k=1` 调用点上下文敏感配置。两种精度下别名集合的差异直接呈现上下文不敏感造成的「串流」误报，使工具不仅能给出结论，也能解释结论的来源与误差。

因此，Provenance 的设计目标并非罗列若干分析算法，而是构建一条**可交叉验证的诊断链**：静态结论可由动态反例证伪，动态结果可由静态切片解释，误报可由更高精度配置消除。

### 1.3 实现层面的两项约束与取舍

为使上述诊断链具备可实现性与可验证性，作出两项工程取舍：

**其一，定义小型命令式语言 PAL 并自主实现前端，而非接入真实语言工具链。** C/Java 等语言的类型系统、指针算术、标准库与并发特性会使各分析模块退化为工程适配，难以在课程规模内把核心算法做扎实。PAL 保留整数运算、分支/循环、函数、数组与堆对象、`input()` 与 `assert()`，剔除与分析主题无关的语法结构；每个 AST 节点携带源码位置 `Span(line, col, end_col)`，保证 TAC、CFG、切片与诊断信息均可向源码追溯。

**其二，全链路共享单一中间表示（TAC + CFG + 调用图）。** 前端仅下降一次，数据流分析、抽象解释、指针分析、SSA、符号执行、PDG 与 SBFL 均消费同一份 IR。唯有如此，各环节的结论才具有共同坐标系：切片所依赖的定值信息来自同一个 Reaching Definitions，符号执行所解析的堆抽象位置来自同一个指针分析，SSA 的 φ 插入所依据的支配边界来自同一个支配树。若各分析各自维护表示，则只是并列脚本，无法构成完整工作台。

### 1.4 输入与输出界定

面向带 `assert` 规约的小型命令式程序，Provenance 的输入为 PAL 源码及可选测试输入集，输出为结构化诊断：静态可证的断言集合、可违反断言的具体反例、失败断言的数据/控制依赖切片、语句可疑度排名，以及 1-minimal 复现输入。该工具既可作为程序分析课程的实验平台（各阶段中间结果均可单独观察，如区间加宽次数、SSA φ 位置、`k=0/1` 别名集合差异），也可端到端演示「证明—反例—定位—最小化」的完整验证与调试流程。

### 1.5 报告组织结构

第 1.1 节提出的四类需求（证明、反例、定位、简化）是本文的问题主线；随后各章按「先建立公共表示，再依次实现四项能力，最后验证与讨论」的工程依赖顺序展开。下表给出问题主线与各章的对应关系，便于对照阅读：

| 主线需求 | 承担章节 | 说明 |
|---|---|---|
| 公共基础 | 第 2、3 章 | PAL 前端、TAC/CFG/支配树/调用图，以及数据流单调框架；既是各分析的共同底座，也为第 8 章切片提供定值信息 |
| 问题 1：安全性证明 | 第 4 章 | 区间抽象解释 + 加宽/变窄 + 条件精化，给出断言四态判定 |
| 问题 2：反例构造 | 第 7 章 | Z3 符号执行求解 `Cond ∧ ¬assert` 生成反例；Concolic/EGT 补足纯符号执行的盲区 |
| 问题 3：故障定位 | 第 8.1～8.2 节 | PDG 数据/控制依赖切片与 SBFL 可疑度排序 |
| 问题 4：输入约简 | 第 8.3 节 | ddmin 将失败输入压缩为 1-minimal 复现条件 |
| 精度与表示支撑 | 第 5、6 章 | Andersen 指针分析与 k-调用点上下文敏感用于消除别名误报并辅助符号执行；SSA 提供单一静态定义的规范形式 |
| 验证与讨论 | 第 9～11 章 | 命令行与示例验证、可靠性与局限分析、对问题主线的总结回应 |

需要说明的是，第 5、6 章并非独立的需求，而是贯穿上述链条的精度与表示支撑：指针分析决定符号执行如何解析堆位置，SSA 则以统一形式组织定义与使用关系。

---

## 2. 语言 PAL 与程序表示

> 阅读定位：建立全链路共用的程序表示底座（对应第 1.5 节的「公共基础」）。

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

> 本章给出通用不动点求解框架及五个实例；其计算结果同时供第 6 章 SSA 剪枝与第 8 章 PDG 切片复用（「公共基础」）。

### 3.1 通用工作表求解器

`dataflow.worklist()` 实现课堂单调框架：

`IN[v] = ⊔ OUT[p] (p ∈ pred(v))`，`OUT[v] = f_v(IN[v])`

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

> 本章回应「问题 1：安全性证明」：在不运行程序的前提下判定断言是否必然成立。

### 4.1 伽罗瓦连接与区间域

具体语义为整数集 `ℤ`，抽象域为闭区间 `[lo, hi]`（`lo/hi ∈ ℤ ∪ {±∞}`，`lo > hi` 表示 `⊥`）：

`α(S) = [min S, max S]`，`γ([a, b]) = { n ∈ ℤ | a ≤ n ≤ b }`

抽象算术按区间端点运算，例如 `[a,b] + [c,d] = [a+c, b+d]`，`[a,b] * [c,d] = [min(ac, ad, bc, bd), max(ac, ad, bc, bd)]`。条件分支采用**反向条件精化**：根据比较指令 `t = (i < 10)` 在 true/false 边上用 `meet` 缩窄 `i` 与常量的区间，实现关系型信息的传播（否则纯区间域无法从 `i < 10` 推出循环不变式）。

### 4.2 加宽保障终止，变窄恢复精度

区间格高度无限，循环迭代可能不收敛。实现 Cousot & Cousot 加宽算子：

`[a, b] ∇ [c, d] = [ c ≥ a ? a : -∞ ,  d ≤ b ? b : +∞ ]`

即下界若下降则跳到 `-∞`，上界若上升则跳到 `+∞`。为避免过早丢失精度，采用**延迟加宽**（前 `WIDEN_DELAY=2` 次仅 join，之后启用加宽）。到达不动点后再执行有限轮**变窄**（`NARROW_ROUNDS=6`）：

`[a, b] Δ [c, d] = [ a = -∞ ? c : max(a, c) ,  b = +∞ ? d : min(b, d) ]`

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

> 本章属于「精度支撑」：通过上下文敏感约束求解减少别名误报，并为第 7 章符号执行提供堆位置解析。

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

> 本章属于「表示支撑」：基于第 2 章的支配边界与第 3 章的活跃变量，为定义-使用关系提供规范形式。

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

> 本章回应「问题 2：反例构造」：当静态证明无法给出确定结论时，通过约束求解生成可复现输入。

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

> 本章回应「问题 3：故障定位」与「问题 4：输入约简」：把已复现的失败转化为语句级线索与最小触发条件。

### 8.1 PDG 与程序切片

`build_pdg()` 在 TAC 节点上构造：
- **数据依赖**：由 `ReachingDefinitions` 求每个使用点的到达定值，仅当定义可达且定义了所用变量时连边；
- **控制依赖**：通过反向 CFG 的**后置支配（post-dominator）**与后向支配边界 PDF 求控制依赖边，能正确处理 `return` 提前退出。

`backward_slice(criterion)` 在 PDG 上反向可达，得到影响失败断言的全部语句。对 `demos/02_buggy_guard.pal`，失败断言所在切片过滤掉了无关分支。

### 8.2 基于频谱的错误定位 SBFL

`build_spectra()` 批量运行测试输入，记录语句覆盖矩阵和每条测试通过/失败；对每条语句统计四元组：

```text
aef = |failed ∩ hit|       anf = |failed ∩ ¬hit|
aep = |passed ∩ hit|       anp = |passed ∩ ¬hit|
```

并计算 Ochiai 与 Tarantula 可疑度排序：

```text
Ochiai    = aef / sqrt((aef + anf) * (aef + aep))
Tarantula = [aef / (aef + anf)] / [aef / (aef + anf) + aep / (aep + anp)]
```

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

## 11. 总结：对问题提出的回应

针对第 1 节提出的四类需求，Provenance 的对应实现与输出如下：

| 问题 | 承担的分析 | 给出的答案 |
|---|---|---|
| 有没有输入一定不出错？ | 区间抽象解释（延迟加宽 + 变窄 + 条件精化） | `proven` / `definitely fails` / `unknown` / `unreachable` 四态判定，且 `proven` 是可靠的 |
| 出错时喂什么输入？ | Z3 符号执行 + Concolic/EGT 补救 | 由 `Cond ∧ ¬assert` 求解出的真实反例，例如 `{seed#0=0}` |
| 问题可能在哪几行？ | PDG 数据/控制依赖切片 + SBFL 可疑度排序 | 影响失败断言的语句子集，以及 Ochiai / Tarantula 排名 |
| 复现输入能再删吗？ | Zeller ddmin | 1-minimal 反例，删去任意元素即不再复现 |

更重要的是这些结论之间的**相互校验**：静态区间分析给出的 `unknown` 会促使符号执行去搜索反例；找到反例后，PDG 切片与 SBFL 把搜索范围从整个程序缩到少数可疑语句；指针分析在 `k=0` 下产生的别名串流，可以在 `k=1` 下被显式消除，从而让用户理解误报的来源。单个分析可能不准，但把它们放在同一套 IR 上彼此印证，诊断结论就比任何单一方法都更可用——这也是从 `spectra-localizer` 演进至 Provenance 的核心动机。

从课程学习角度看，本项目覆盖了程序表示、数据流单调框架、抽象解释、过程间与指针分析、SSA、约束求解与符号执行、错误定位与测试全部 8 个模块；但这些知识并非按列表逐项实现，而是围绕「一条可验证的诊断链」组织起来：IR 是公共语言，可靠性与精度是贯穿各环节的取舍标准。5 个内置示例与 17 个单元测试分别验证了这条链上的关键交接点（加宽收敛、上下文敏感消除串流、φ 插入、反例生成、切片与 1-minimal 约简），所有核心算法均自主实现，仅以 `z3-solver` 作为 SMT 后端。
