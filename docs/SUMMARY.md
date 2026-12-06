# 项目总结（截至 2026-11-29）

> **2026-12-06 更新**：顶部“规模/已完成”表是 2026-11-29 的旧快照；当前实测为
> **216 个源文件 / 30,458 行 / 999 条 theorem/lemma / 10058 jobs / AUDIT PASSED**。
> 逐项完成度与“不要重做”清单见
> [docs/formalization/LEAN-COMPLETION-AUDIT.md](formalization/LEAN-COMPLETION-AUDIT.md)。

本目录是「条件性哥德巴赫证明 + Lean 形式化」的完整工作区。

## 一、已完成

| 项 | 内容 | 位置 |
|---|---|---|
| **Thm 7.1 区间算术** | N=90014 上余量 32.54%（另 90026：13.92%、40022：0.329%），精确有理 + 区间算术 | lean/paper/src/Certified.lean 等 |
| **Thm 5.1 Courant–Fischer** | 全 g 上确界的 Green 核闭式 | lean/paper/src/Variational.lean |
| **grh-compact 编译** | 796 文件 / 112,854 行 / 9843 任务 / 零错误 / 796 olean | lean/grh-lean/grh-compact |
| **Prop 3.5** | **论文层面**: e^s 项完整；e^{2s} 常数从错误的 3/8 修正为 1/2 并给出证明。**Lean 层面**: $e^{2s}$ 的精确有限和形式 **以及带显式误差项的渐近** 均已形式化（45 条声明），精确形式经 312 组暴力比对 | docs/paper/main.tex + lean/paper/src/CountCoprime.lean |
| **9 黑箱中的 3 个** | Lemma 4.1（K_-）、Lemma 5.2（等距）、Prop 3.2（正性+核+秩界） | lean/paper/src/ |
| **Prop 4.5** | 以 (2.12) 右端为定义组装完成 | lean/paper/src/ENConcrete.lean |

## 二、Lean 形式化规模

- 83 个源文件、6,477 行
- 272 条定理/引理，全部经 audit_all.py 审计（含 Prop 3.5 的 $e^{2s}$ 计数链 45 条）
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
| 9 黑箱中其余 6 个 | 需要 Mathlib 完全没有的对象：(2.12) 恒等式、Lemma 4.3 的亚纯延拓、第 5-6 节轮廓积分、第 7 节 Hardy 空间（Lemma 3.4 已于 2026-12-03 完成，见 `docs/LEMMA34-STATUS.md`） |
| Hexagon 的 Thm 6.1 | 527 行矩阵元恒等式 |
| 无条件化 | 数学上不可能：会直接证明哥德巴赫猜想 |

Li-Liu 的条件性主定理本身没有被形式化，而它是本项目的最终目标。

## 五、诚实声明

- 所有缺口、纠正、撤回都记录在 lean/VERIFICATION.md（774 行）与 lean/BLOCKERS.md（414 行）
- 失败的证明是删除的，不留下 sorry 充数
- 论文本身只被修改了有充分证据的那处常数

## 六、九黑箱逐项状态

Li–Liu 论文把分析部分压成 9 个黑箱。逐项状态如下（这是本项目最诚实的一张表）：

| # | 黑箱 | 内容 | 状态 |
|---|---|---|---|
| 1 | Lemma 4.1 | $K_-$ 的显式公式（含带符号和） | **完整闭合** |
| 2 | Lemma 5.2 | 等距 (5.3)（含全纯性与线性性） | **完整闭合** |
| 3 | Prop 3.2 | 正性（Gram 恒等式 + 核描述 + 秩界 + 计数 $\varphi(N)/2$） | **完整闭合** |
| 4 | Prop 4.4 | $K_N$ 全纯；(2.12) 恒等式 | **已完成**（(2.12) 恒等式 `KModelContinuation.KNc_eq_212`，Round 163） |
| 5 | Prop 4.5 | $E_N$ 的组装 | **完成**（以 (2.12) 右端为定义） |
| 6 | Lemma 3.4 | $g_\chi$ 的对数增长界（(3.6)/(3.8)/(3.9)） | **已完成**（2026-12-03，见 `docs/LEMMA34-STATUS.md`；余论文引用 `Lemma33Data`/`heuler`） |
| 7 | Lemma 7.1 | 残差积分求值 | **部分完成**：衰减估计 (7.1) 与 (7.9) 已形式化（`MellinDecaySix.norm_mellin_decay_six` 等）；GRH 下的围道恒等式 (7.2)/(7.3) 未做（依赖 Lemma 3.4/围道平移） |
| 8 | Lemma 7.2 | 残差积分求值（续） | **完整闭合**：7.4–7.12 全部形式化，终装 `H0Seven12Full.seven12_double_contour_eq`、`H0Seven12Diag.seven5_double_contour_eq` |
| 9 | Prop 7.4 | 精确平方范数（Fourier–Laplace 表示） | **未开始**：需要条带 Hardy 空间；App K sharpness 情形 (ii) 需要其 Riesz 向量 |

**7/9 完整闭合，1/9 部分完成，1/9 未开始。**

> 注：第 7 行的 (7.2)/(7.3) 是 Li–Liu Lemma 7.1 中的两个 GRH 围道恒等式，不是 Lemma 7.2；(7.5)/(7.6) 属于 Lemma 7.2，已完成。

## 七、本 session 的过程教训（全部来自实际碰壁）

1. **公式必须从 PDF 用 `pdftotext -layout` 读**，OCR 的 `.txt` 会把无穷 Euler 乘积读成有限乘积。
2. **检查器的输出被截断比没有检查器更糟** —— `audit_all.py` 曾因 `#print axioms` 换行只取第一行，产生假的 FAILED。
3. **门禁只覆盖部分仓库会悄悄缩小「绿色」的含义** —— `commit.sh` 曾只 `git add lean/`，论文修正从未提交。
4. **修剪之后要数声明数** —— 一次 `rfind` 修剪误删了一条未提交的定理，git 救不回来。
5. **把精确错误写进 `BLOCKERS.md` 能省下盲重试** —— 互素指示函数与 $m$ 下方计数都是这样一次闭合的。
6. **`omega` 不能处理双变量乘积** —— 遇到 $k\cdot N$、(m+a)/N * N 这类项必须换 `Nat` 引理或 `calc`。
7. **证明助手检查的是「证明证了那个陈述」，不是「那个陈述是想要的」** —— $\frac38$ 的错误只能靠外部数值发现。

---

**2026-12-06 更新（K 块）**：Theorem 3.2 的 K 块消失已在数学上解决：正确阈值 `e^Ξ≤N/2`，精确闭式 `⟨K_N h,h⟩=Σ_{k≥1}𝔖(kN)F_h(kN)`（`docs/archive/K-block-N2-attack-v2.md`；referee: `docs/archive/K-block-referee-report.md`）；旧 `N²/2` 为假（`v_N` 反例）。论文 `main.tex` 已按 N/2 修订并编译通过；Lean 尚未形式化该分析证明，`hKvan` 仍为显式假设。
