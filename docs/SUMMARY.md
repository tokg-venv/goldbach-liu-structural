# 项目总结（截至 2026-11-29）

本目录是「条件性哥德巴赫证明 + Lean 形式化」的完整工作区。

## 一、已完成

| 项 | 内容 | 位置 |
|---|---|---|
| **Thm 7.1 区间算术** | N=90014 上余量 32.54%（另 90026：13.92%、40022：0.329%），精确有理 + 区间算术 | lean/paper/src/Certified.lean 等 |
| **Thm 5.1 Courant–Fischer** | 全 g 上确界的 Green 核闭式 | lean/paper/src/Variational.lean |
| **grh-compact 编译** | 794 文件 / 112,827 行 / 9843 任务 / 零错误 / 794 olean | lean/grh-lean/grh-compact |
| **Prop 3.5（论文层面）** | e^s 项完整；e^{2s} 常数从错误的 3/8 修正为 1/2 并给出证明 | docs/paper/main.tex |
| **9 黑箱中的 3 个** | Lemma 4.1（K_-）、Lemma 5.2（等距）、Prop 3.2（正性+核+秩界） | lean/paper/src/ |
| **Prop 4.5** | 以 (2.12) 右端为定义组装完成 | lean/paper/src/ENConcrete.lean |

## 二、Lean 形式化规模

- 83 个源文件、6,099 行
- 258 条定理/引理，全部经 audit_all.py 审计
- 无 sorry、无 admit、无 axiom、无 native_decide
- 公理依赖仅 propext、Classical.choice、Quot.sound
- 构建绿色（lake build，9130 任务）

## 三、发现的论文错误

Prop 3.5 的常数 3/8 是错的，正确值为 1/2。

手算：令 X = e^Xi、e^s = 2X/N。每个与 N 互素的 m <= X 有约 2X/N 个配对 n，
而这样的 m 有约 (phi(N)/N) X 个，故

    |P| ~ (2X/N) * (phi(N)/N) * X = (1/2) phi(N) e^{2s}.

数值：N=2003 时 |P|/(phi(N) e^{2s}) 随 X 取 0.475 -> 0.492 -> 0.497 -> 0.4991，
收敛到 1/2 而非 3/8。

## 四、未完成（及其原因）

| 项 | 原因 |
|---|---|
| 9 黑箱中其余 6 个 | 需要 Mathlib 完全没有的对象：(2.12) 恒等式、Lemma 4.3 的亚纯延拓、Lemma 3.4 的零点计数、第 5-6 节轮廓积分、第 7 节 Hardy 空间 |
| Hexagon 的 Thm 6.1 | 527 行矩阵元恒等式 |
| 无条件化 | 数学上不可能：会直接证明哥德巴赫猜想 |

Li-Liu 的条件性主定理本身没有被形式化，而它是本项目的最终目标。

## 五、诚实声明

- 所有缺口、纠正、撤回都记录在 lean/VERIFICATION.md（约 700 行）与 lean/BLOCKERS.md（约 300 行）
- 失败的证明是删除的，不留下 sorry 充数
- 论文本身只被修改了有充分证据的那处常数
