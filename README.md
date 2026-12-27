# Provenance

**Provenance** 是一个面向带 `assert` 规约的小型命令式程序的**程序分析工具**：把源码自动翻译成统一的中间表示，然后组合静态证明、动态反例生成与故障定位，回答「断言是否必然成立」「若不成立该输入什么」「问题可能在哪几行」「复现输入能否进一步缩短」四类问题。

它自带一门小型语言 **PAL（Program Analysis Language）** 的完整前端，所有核心分析均建立在同一个 TAC / CFG / 调用图之上，形成一条可交叉验证的诊断链：

```
PAL 源码 → 词法/语法 → AST → 三地址码 TAC → CFG / 调用图 / 支配树 / DF⁺
        ├─ 过程内数据流：五大经典分析 + 单调工作表不动点
        ├─ 抽象解释：区间域 + 加宽/变窄 + 分支条件精化 + 断言验证
        ├─ 过程间与指针分析：Andersen inclusion 约束 + k-调用点上下文敏感
        ├─ SSA：DF⁺ φ 函数插入 + 支配树重命名
        ├─ 符号执行 / Concolic：Z3 SMT 求解 + 反例生成 + EGT 具体补救
        └─ 错误定位：PDG 切片 + SBFL(Ochiai/Tarantula) + ddmin 差异调试
```

本项目**不调用现成静态分析器**：除 `z3-solver` 作为约束求解器外，词法、语法、IR、CFG、支配计算、工作表求解、Andersen 约束求解、SSA 构造、符号执行与错误定位均为独立实现。

> 完整中文项目报告：[REPORT.md](REPORT.md)

## 快速开始

```bash
pip install z3-solver        # 唯一外部依赖
PYTHONPATH=src python3 -m pal.cli demo-suite
python3 -m unittest discover -s tests -v
```

对单个程序运行全部分析：

```bash
PYTHONPATH=src python3 -m pal.cli analyze demos/01_loop_intervals.pal --all
PYTHONPATH=src python3 -m pal.cli analyze demos/02_buggy_guard.pal --symbolic --concolic --sbfl
PYTHONPATH=src python3 -m pal.cli analyze demos/03_context_sensitivity.pal --pointer 0
PYTHONPATH=src python3 -m pal.cli analyze demos/03_context_sensitivity.pal --pointer 1
PYTHONPATH=src python3 -m pal.cli analyze demos/01_loop_intervals.pal --json
PYTHONPATH=src python3 -m pal.cli analyze demos/01_loop_intervals.pal --dot
PYTHONPATH=src python3 -m pal.ddmin_driver demos/02_buggy_guard.pal --seed=0,0,0,0,0
```

也可以加 `src` 到 `PYTHONPATH` 后在 Python 中直接调用各模块（`pal.syntax`, `pal.ir`, `pal.dataflow`, `pal.pointer`, `pal.ssa`, `pal.symbolic`, `pal.fault_localizer`, `pal.ddmin_driver`）。

## 目录结构

```
src/pal/
  syntax.py           PAL 词法、AST、递归下降解析器
  ir.py               TAC Lowering、CFG、支配树、DF、调用图
  dataflow.py         单调工作表框架、五大经典分析、区间抽象解释
  pointer.py          Andersen 约束求解、上下文敏感过程间指针分析
  ssa.py              DF⁺ φ 插入与 SSA 重命名
  symbolic.py         Z3 符号执行、Concolic/EGT 测试
  fault_localizer.py  PDG 切片、SBFL、ddmin
  cli.py              命令行驱动与 demo-suite
demos/                5 个覆盖不同技术组合的 PAL 示例程序
tests/test_pal.py     17 个单元测试
REPORT.md             完整中文项目报告
```

## 示例：区间分析证明循环后置条件

```pal
fn main() {
    let i = 0;
    while (i < 10) { i = i + 1; }
    assert(i == 10, loop_postcondition);
}
```

```
=== Interval analysis (14 steps, 4 widenings) ===
    B1 IN : i[0, 10]
       OUT[false -> B3]: i[10, 10]
       OUT[true -> B2]: i[0, 9]
    B2 IN : i[0, 9]
       OUT[uncond -> B1]: i[1, 10]
    B3 IN : i[10, 10]
  assert(loop_postcondition) @ line 9: proven (cond ∈ [1, 1])
```

## 示例：符号执行生成反例

```
$ PYTHONPATH=src python3 -m pal.cli analyze demos/02_buggy_guard.pal --symbolic
=== Symbolic execution: 2 states, 3 SMT queries, 11 TAC instructions covered (complete) ===
  [assertion failure] main line 8 (lower_guard_bug): counterexample {seed#0=0} | path: main:5
```

---

## 课程知识点覆盖（8/8 项）

| 课程模块 | 本项目的实现 |
|---|---|
| 程序表示 | `syntax.py` 词法/递归下降 AST；`ir.py` 单操作符 TAC、三条 leader 规则划分基本块、`true/false/uncond` 标注 CFG、调用图 |
| 数据流分析（单调框架） | `dataflow.py` 通用 worklist；符号、可达定值、可用表达式、活跃变量、繁忙表达式五大分析 |
| 抽象解释与数值域 | `dataflow.py` 区间域 `[lo, hi]`、伽罗瓦连接语义、延迟加宽 + 变窄、分支条件反向精化、断言三类判定 |
| 过程间分析 | `ir.py` 调用图；`pointer.py` 实参→形参、返回值回传、`k` 调用点克隆，演示上下文不敏感“串流” |
| 指针分析 | `pointer.py` Andersen 四类约束（`&`、copy、`*b` 读、`*a` 写）+ 域敏感堆单元不动点 |
| SSA 与稀疏分析 | `ir.py` 迭代支配 / idom / DF；`ssa.py` DF⁺ φ 插入 + 支配树栈重命名 |
| 约束求解与符号执行 | `symbolic.py` Z3 路径条件合取、分支复制、`Cond ∧ ¬assert` 反例；Concolic/EGT 具体补救 |
| 错误定位与测试 | `fault_localizer.py` PDG 数据/控制依赖切片；SBFL 覆盖矩阵 + Ochiai/Tarantula；ddmin |
