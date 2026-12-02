# (3.9) 的技术方案：零点级数的有限和估计

> Lemma 3.4 的最后一项是增长界 (3.9)。它不能从 (3.6)/(3.8) 的等式直接得到：
> 需要控制零点级数 `Z_χ(s) = Σ_γ (1/(s−iγ) − 1/(3/2−iγ))`。本文档给出精确路线
> 与 Lean 侧的落点，避免后续盲试。

## 0. 结论先行

- `Z_χ` 在 Lean 中是 `tsum`，`tsum` 对不可和族取 0，因此**必须先证可和性**；
- 可和性的关键工具已找到：`summable_of_sum_le`（Mathlib，
  `Topology/Algebra/InfiniteSum/Real.lean`）：非负实函数若所有有限和 ≤ c，则 `Summable`；
  即只需证明**一致的有限和界**，不需要先构造可和优级数；
- 有限和界用论文的证明：按单位条带分组 + 二进分组；
- 已完成的 (3.5) ⇒ 全局计数（`Lemma34ZeroCount.zeroCountUpTo_le`）可用于「远 γ」的二进分组；
- 剩余工作是纯估计（约 2–4 轮），无新的研究级障碍。

## 1. 精确要证的界

对紧条带 `I = [a,b]`（`0 < a ≤ b`）与 `t ∈ ℝ`，令 `T = |t| + 2`, `s = σ + it`（`σ ∈ I`）。
目标：存在常数 `C_I`（只依赖 `a,b`）使

  `‖g_χ(σ+it)‖ ≤ C_I · log(N(T+2)) · log(T+2)`   （(3.9) 的证明给出的形式）

从而 `≤ C_I' · log²(N(T+2))`（因 `N ≥ 1`）。

分解（`gchi_eq_lemma34`）：`g_χ = Z_χ + const + ½Γ差 + e_χ(1/2+s) − e_χ(2)`。

## 2. 三个估计

### (A) 零点级数 `Z_χ`（核心）

逐项恒等：`1/(s−iγ) − 1/(3/2−iγ) = (3/2−s)/((s−iγ)(3/2−iγ))`。

**A1（近区，|γ| ≤ 2T）**：按单位条带 `[j, j+1)` 分组。设 `d_j = max(1, |j−t|)`。
用 `|s−iγ| ≥ max(σ, |t−γ|) ≥ ...`、`|3/2−iγ| ≥ max(3/2, |γ|)` 与 `|3/2−s| ≤ T + b + 3/2` 得

  `‖term‖ ≤ C_I / d_j`（`|γ| ≥ 2` 时；`|γ| ≤ 2` 的条带只有 O(1) 个，单独吸收）

于是近区贡献

  `≤ C_I · Σ_{j: |j|≤2T} #(strip_j) / d_j`
  `≤ C_I · C · log(N(T+2)) · Σ_{j≤3T} 1/(1+|j−t|)`
  `≤ C_I' · log(N(T+2)) · log(T+2)`。

**A2（远区，|γ| > 2T）**：此时 `|t| ≤ |γ|/2`，`|s−iγ| ≥ |γ|/2`，`|3/2−iγ| ≥ |γ|`，
故

  `‖term‖ ≤ C_I · T / |γ|²`。

二进分组 `|γ| ∈ [2^k T, 2^{k+1} T)`，用 `zeroCountUpTo_le`：
第 k 层零点数 `≤ C (2^{k+1}T+2) log(N 2^{k+1}T)`，故

  `Σ_k C (2^k T) log(N 2^k T) · T/(2^k T)² = C Σ_k log(N 2^k T) · 2^{-k} −`
  `≤ C' log(N(T+2))`。

### (B) `Γ` 差项

由 `Lemma33Data.gamma_stirling`（已作为显式假设）：`≤ C_I log(T+2)`。

### (C) `e_χ` 项

`|e_χ(u)| ≤ Σ_{p|N, p∤d_χ} log p / (p^{Re u} − 1) ≤ log N / (2^{1/2+δ} − 1)`；
用 `Σ_{p|N} log p ≤ log N`（即 `log rad(N) ≤ log N`）与 `‖χ*(p)‖ = 1`（`p∤d_χ` 时 p 是单位）。
故 `‖e_χ(1/2+s)‖ + ‖e_χ(2)‖ ≤ C log N ≤ C log(N(T+2))`。

### (D) 常数项 `(L'/L)(2,χ)`

需要 `‖logDeriv L 2‖` 对 `χ ∈ X_N^-` 的一致 `O(log N)` 界；可用 Euler 乘积 `L'/L(2) = e_χ(2) + L*'/L*(2)`
与 `L*'/L*(2) = O(1)`（`L*` 在 `Re > 1/2` 非零且分母远离零）得到，或作为 (3.8) 的同类初等估计处理。

## 3. Lean 侧落点

1. `term` 与逐项界：`lemma norm_paired_term_le_near`、`norm_paired_term_le_far`（用 `norm_inv`、
   `Complex.norm_cpow_eq_rpow_re_of_pos`、`abs_le` 等）；
2. 有限和界：对任意 `Finset ℤ`，按条带分解；条带用 `ZeroEnumeration.strip_card_bound` 给的
   `Finset`；远区用 `zeroCountUpTo_le` 的计数 + 二进分组（需要 `Nat.floor`/`Nat.log2` 型索引，
   或用 `Nat.ceil` 与 `Finset.range` 手工构造二进块）；
3. `summable_of_sum_le` 得 `Summable (fun n => ‖term n‖)`，再用 `Summable.of_norm` 与
   `norm_tsum_le_tsum_norm` 得 `‖Z_χ‖ ≤ C_I log(N(T+2)) log(T+2)`；
4. 组装 `(3.9)`（加法三角不等式 + (B)(C)(D)）。

## 4. 风险

- 第 2 步的索引/二进分组是纯技术活，可能 1–2 轮调通；
- `‖χ*(p)‖ = 1` 需要 Dirichlet 特征在单位上的取值范数引理（Mathlib 名称待查）；
- 若某步卡住，退路是只证**多项式**版本 `‖g_χ‖ ≪_I (1+|t|)^K log^A N`：
  对下游 Thm 3.1/3.2 的围道平移足够（Φ̃ 超多项式衰减），但**不是**论文的 (3.9)，
  必须在文档中如实标注，不能冒充 (3.9)。

