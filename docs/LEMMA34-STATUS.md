# Lemma 3.4 的证明与整数枚举（2026-12-07 更新）

> 本文件是「把 Li–Liu Lemma 3.4 形式化完成」目标的验收记录。
> 每一条都对应仓库里可核查的 Lean 声明；未完成项明确标注，不冒充完成。

## 当前可用的定理

`lemma34_integer_form` 对每个奇特征给出同一个双向单调整数枚举，满足原文 (3.6)、(3.8) 和 (3.9)。`exists_zeroEnumeration_lemma33Data` 构造该枚举以及它与全部零点出现次数之间的双射，同时给出 `Lemma33Data`。[整数枚举与三个原式](../lean/paper/src/Lemma34Enumeration.lean)

证明先在实部为 3 的直线上比较完成 L 函数的对数导数。Gamma 项的实部在正、负两个方向上都趋于无穷，L 函数项有一致界。Hadamard 差分迫使两个方向上都存在任意远的零点。按虚部和重数标签排序后，每个有界区间中只有有限多个元素，整个有序集与整数序同构。[零点高度](../lean/paper/src/Lemma34ZeroHeights.lean)

对奇特征和 `0 < Re s`，(3.6) 由 `canonicalZchi_eq_logDeriv` 给出，(3.8) 由 `gchi_eq_lemma34_canonical` 给出。零点按原始 L 函数的解析重数求和，`canonicalZchi_summable_norm` 证明级数绝对收敛，`canonical_zero_strip_count` 给出 (3.5) 的一致条带计数。[零点展开与计数](../lean/paper/src/Lemma34Canonical.lean)

对每个紧区间 `[a,b] ⊂ (0,∞)`，`gchi_uniform_log` 给出 `‖gχ(σ+it)‖ ≤ C(a,b) log(N(|t|+2))`，常数对所有非主特征、模数和高度一致。这蕴含 (3.9) 的乘积界。[一致增长界](../lean/paper/src/Lemma34UniformGrowth.lean)

`logDeriv_eq_primitive_add_echi` 证明 Euler 因子关系。`gammaLogDeriv_strip` 通过拆分绝对收敛的 digamma 级数证明所需的对数界。旧 `ZeroEnumeration` 的字段记录零点的覆盖和条带计数。若整数枚举逐项对应到按解析重数计数的零点，`lemma33Data_of_zeroIndex_equiv` 提供旧接口的两个解析前提。[Gamma 估计](../lean/paper/src/Lemma34GammaStrip.lean)

## 一、已完成的 Lean 模块（全部 `lake build` + `audit_all.py` 通过）

| 模块 | 内容 |
|---|---|
| `Lemma34Hyp.lean` | `Zchi`、`echi`、`completedPrimitiveL`、`ZeroEnumeration`（(3.5) 条带计数）、`Lemma33Data`（(3.4) 零点展开 + Stirling） |
| `Lemma34ZeroCount.lean` | (3.5) ⇒ 全局零点计数 `#{γ : |γ|≤T} ≪ log N · T log T`（`zeroCountUpTo_le`） |
| `Lemma34Zchi.lean` | `Zchi_eq_logDeriv`：`Λ′/Λ(1/2+s) − Λ′/Λ(2) = Z_χ(s)`（由 (3.4)） |
| `Lemma34Identity.lean` | 分解 `Λ′/Λ`；**(3.8) 恒等式 `gchi_eq_lemma34`** |
| `Lemma34Growth.lean` | (3.9) 组装定理 `gchi_growth_of_residual`（显式假设 `Lemma34Residual`） |
| `Lemma34EchiBound.lean` | `‖e_χ(u)‖ ≤ log N/(√2−1)`（`norm_echi_le`） |
| `Lemma34LDerivTwo.lean` | `‖(L′/L)(2,χ)‖ ≤ Σ Λ(n)/n²`（`log_deriv_two_bound`） |
| `Lemma34ZeroTerm.lean` | (3.9) 逐项界 `norm_Zchi_term_le` |
| `Lemma34StripSum.lean` | 条带求和部分分式恒等式与调和数上界 |
| `Lemma34LocalCount.lean` | 局部零点计数 `zeroCount_interval_le`（任意区间） |
| `Lemma34Shell.lean` | 二进壳层 `dyadicIndex` 与 `inv_one_add_le_dyadic` |
| `Lemma34ShellSum.lean` | 按壳层分组求和 `sum_inv_one_add_le_shell` |
| `Lemma34NearSum.lean` | 近区 `Σ 1/(1+|t−γ|)` 估计 `sum_inv_one_add_abs_sub_le` |
| `Lemma34Geom.lean` / `Lemma34GeomWeighted.lean` | 几何级数尾和引理 |
| `Lemma34FarSum.lean` | 远区 `Σ T/γ²` 估计 `sum_far_le` |
| `Lemma34Region.lean` | 三区点态因子 + dyadic 对数界 |
| `Lemma34ZeroGrowth.lean` | **`zero_sum_growth_holds`（本轮完成）**、`lemma34_residual_holds`、**`gchi_growth`（(3.9) 无残余）** |

## 二、旧整数枚举接口的显式参数

1. **(3.6)**：`Zchi_eq_logDeriv`（`Lemma34Zchi.lean`），假设：`Lemma33Data`、`0 < Re s`；
2. **(3.8)**：`gchi_eq_lemma34`（`Lemma34Identity.lean`），假设：`Lemma33Data`、`χ.Odd`、
   `heuler : (L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）、`0 < Re s`；
3. **(3.9)**：`gchi_growth`（`Lemma34ZeroGrowth.lean`），假设：`Lemma33Data`、`χ.Odd`、
   `heuler`、`N≥2`；**不再有 `zero_sum_growth` 或其它残余假设**。

注：`gchi_growth_of_residual` 仍保留在 `Lemma34Growth.lean` 中作为通用组装定理；
`lemma34_residual_holds` 证明其 `Lemma34Residual` 前提可无条件满足，因此
`gchi_growth` 直接调用两者即可（实现路径：`gchi_growth_of_residual H hχodd heuler hN
(lemma34_residual_holds Z)`）。

## 三、旧接口的输入及其证明

### A. Mittag-Leffler 展开与 Gamma 估计

`completedPrimitiveL_logDeriv_difference` 对任意两点 `Re u, Re v > 1/2` 证明项目归一化下的 Hadamard 恒等式。`gammaLogDeriv_strip` 证明旧结构的 Stirling 字段。整数指标和按重数计数的原始零点指标之间的逐项双射把二者组装成 `Lemma33Data`。

### B. Euler 因子关系

`logDeriv_eq_primitive_add_echi` 对 `Re u > 1/2` 的奇特征证明旧接口中 `heuler` 的原式。[Lean 声明](../lean/paper/src/Lemma34Canonical.lean)

### C. `zero_sum_growth`：已证（R138–R141）

`‖Z_χ(σ+it)‖ ≤ C_I log(N(|t|+2))(1+log(|t|+2))`，`T=|t|+2` 已由
`zero_sum_growth_holds` 完整证明，证明结构：

1. 逐项界 `norm_Zchi_term_le`；
2. 零点按 `|γ|<T/2`、`T/2≤|γ|<2T`、`|γ|≥2T` 三区分解
   （近/中区 `sum_inv_one_add_abs_sub_le`，远区 `sum_far_le`，点态因子 `Lemma34Region`）；
3. 三区统一为 `L=log(NT)(1+logT)`（`Lemma34ZeroGrowth` 的三条对数引理 + dyadic 界）；
4. 有限和界对任意有限 `S` 一致 ⇒ `summable_of_sum_le`；
5. `norm_tsum_le_tsum_norm` + `Real.tsum_le_of_sum_le` 得 `‖Z_χ‖` 界。

模块链：`Lemma34ZeroTerm` → `Lemma34StripSum` → `Lemma34LocalCount` → `Lemma34Shell`
→ `Lemma34ShellSum` → `Lemma34NearSum` → `Lemma34Geom` → `Lemma34GeomWeighted`
→ `Lemma34FarSum` → `Lemma34Region` → `Lemma34ZeroGrowth`。

### D. (d) Thm 3.1/3.2 的围道平移（部分形式化（截至 Round 158），与 Lemma 3.4 相互独立）

`Operator.lean` 中 `PNQuadFormIdentity`（148 行）与 `KNVanishes`（172 行）是**抽象命题**：
前者断言 `quad h = quadForm M H (charFactorNat N)`，即 Euler 乘积展开 + 围道平移后的
算术双和恒等式；后者断言 K 块为零。二者都不是由 Lemma 3.4 单独推出的：还需

1. `L′/L` 的 Dirichlet 级数展开（已有 `LogDerivEuler.logDerivEulerExpansion`）；
2. 竖线/矩形围道上的逐项积分与平移。现在 (3.9) 已可作为增长输入，但 Mathlib 尚无
   Mellin 反演/围道平移的现成设施，需要自建复分析积分层；
3. 字符正交性与 `φ(N)` 平均。

最早仓库只在 `PN_collapse`、`T_quadForm_vanishes` 中以假设形式使用它们；Round 154 后 `hD` 已是定理，Round 155–158 又把 P 块接口与类限制装配补成定理，剩余缺口见 §四验收表。

#### D.1 已完成（Round 144）：Mellin 围道平移层

新增 `ContourShiftMellin.lean` 与 `ContourShiftGchi.lean`，复用 `H0Seven12Shift.vertical_contour_shift`
（(7.12) 的矩形围道平移）：

| 声明 | 内容 |
|---|---|
| `mellinKernel_differentiableOn` | `s ↦ n^{-s} h(s)/(1+s)` 在 `Re s > 0` 全纯（`n ≥ 1`） |
| `norm_mellin_pow_le` | `‖n^{-(σ+it)}‖ ≤ 1`（`n ≥ 1`, `σ > 0`） |
| **`mellin_vertical_shift`** | `0 < a ≤ b`、`h` 在 `Re s>0` 全纯且 `‖h(σ+it)‖ ≤ C(1+|t|)^{-2}` ⇒ `∫ n^{-(a+it)}h(a+it)/(1+a+it) = ∫ n^{-(b+it)}h(b+it)/(1+b+it)` |
| **`HlineOf`, `HlineOf_shift`** | 论文的 `H(n)` 及其**线无关性**（与哪条竖线无关） |
| `integrable_kernel_line` | `‖h‖ ≤ C(1+|t|)^{-2}`、`σ ≥ 0` ⇒ `h(σ+it)/(1+σ+it)` 可积 |
| `log_growth_le_quad` | `log(N(|t|+2))·(1+log(|t|+2)) ≤ 6N(1+|t|)²` |
| **`gchi_mellin_shift`** | **`g_χ` 的平移**（Round 145）：`0<a≤b`、`g_χ` 在 `Re s>0` 全纯、(3.9) 的增长、`h` 的四次衰减 ⇒ `∫_t n^{-(a+it)}g_χh/(1+a+it) = ∫_t n^{-(b+it)}g_χh/(1+b+it)` |
| `summable_vonMangoldt_rpow` | `σ>1 ⇒ Σ_n Λ(n)n^{-σ} < ∞`（由 `Λ ≤ log n ≤ n^ε/ε`） |
| **`gchi_line_expansion`** | **Euler 展开**（Round 146）：`c>1/2` ⇒ `∫_t g_χ(c+it)h(c+it)/(1+c+it) = -Σ_n Λ(n)χ(n)∫_t n^{-(1/2+c+it)}h(c+it)/(1+c+it)`；三块 = 逐点 Dirichlet 级数 + `integral_tsum_of_summable_integral_norm` + 提出常数 |

这就是 §三.D 第 2 条要求的「竖线积分与平移」层。

#### D.2 已完成（Round 147）：单槽功能封口

`ContourSingleSlot.lean` 把前两层拼成一条定理：

| 声明 | 内容 |
|---|---|
| `cpow_inv_half_add` | `(n^{1/2+s})⁻¹ = n^{-1/2}·n^{-s}` |
| **`gchi_single_slot`** | `0<α≤c`、`c>1/2`、`g_χ` 全纯 + (3.9)、`h` 的四次/二次衰减 ⇒ `∫_t g_χ(α+it)h(α+it)/(1+α+it) = -Σ_n Λ(n)χ(n)n^{-1/2}H(n)`，`H(n)=HlineOf h α n` |

拼法：`gchi_mellin_shift`（α→c，取 `n=1`）+ `gchi_line_expansion`（c 上展开）+
`HlineOf_shift`（把每个 `n^{-s}` 从 c 推回 α）。这就是论文的「单槽功能」`Λ_χ(h)`。

#### D.3 已完成（Round 148）：正交性桥 + 二次型装配

`ContourQuadForm.lean`：

| 声明 | 内容 |
|---|---|
| `chi_eq_zero_of_not_isUnit` / `chi_conj_eq_inv` | 非单位上 `χ=0`；单位上 `conj χ(n)=χ(n⁻¹)` |
| `odd_indicator_eq_projector` | `[χ odd] = (1-χ(-1))/2` |
| `charFactorNat_eq_ite` | `charFactorNat` = 两个 `ZMod` 指示函数之差（`n` 为单位时） |
| **`charFactorNat_eq_charAverage`** | **正交性桥**：`charFactorNat N m n = (2/φ)Σ_χ [odd] χ(m)conj χ(n)`，由 `odd_orthogonality` 搬运 |
| `sum_odd_chi_mul_conj` | `Σ_χ [odd] χ(m)conj χ(n) = (φ/2)·charFactorNat N m n` |
| **`charSum_sq_eq_doubleSum`** | `(2/φ)Σ_χ [odd] ‖Σ_{n∈s} a_n χ(n)‖² = Σ_{m,n∈s} a_m conj(a_n) charFactorNat N m n` |
| `slotCoeff_mul_conj` | `slotCoeff m · conj(slotCoeff n) = lambdaWeight m n · H m · conj(H n)` |
| **`charSum_sq_eq_quadForm`** | `(2/φ)Σ_χ [odd] ‖Σ_{n≤M} slotCoeff n χ(n)‖² = quadForm M H (charFactorNat N)` |
| **`P_block_eq_quadForm`** | 若每个 `Λ_χ` 等于截断单槽和，则 P 块 `= quadForm M H (charFactorNat N)` |

#### D.4 `Γ×Γ` Fubini：**不再需要**

原计划里的「`Γ×Γ`（4 个线对）上的 Fubini」被 D.2 消掉了：`gchi_single_slot` 已把
每条竖线上的围道积分精确求成离散级数，于是 `⟨P_N v,v⟩` 的「双围道二次型」是一个
**有限双和**，只需 `Finset.sum_comm`，不需要任何测度论换序。这是先做封口再装配的直接收益。

#### D.5 已完成（Round 149）：带限截断 + 两线组合

`ContourTruncation.lean`：

| 声明 | 内容 |
|---|---|
| `HlineOf_eq_Hweighted` | `HlineOf h σ n = Hweighted σ (t ↦ h(σ+it)) n`（`rfl`） |
| **`HlineOf_eq_zero_of_band`** | **截断**：`Integrable (t ↦ h(σ+it))`、`FourierSupported Ξ (t ↦ h(σ+it))`、`-1<σ`、`e^Ξ<n` ⇒ `HlineOf h σ n = 0` |
| `HcontourOf` | 两线功能 `HlineOf h α n + HlineOf h β n` |
| `HcontourOf_eq_zero` | 两线都带限 ⇒ 整条 `Γ_N` 上消失 |
| `tsum_eq_sum_Icc_of_zero` | 支撑有限 ⇒ `∑' = ∑_{n=1}^M`（不需要可和性） |
| **`gchi_single_slot_finite`** | 单线公式截断到 `M` |
| **`gchi_contour_finite`** | **两线**：`∫_α + ∫_β = -∑_{n≤M} Λ(n)χ(n)n^{-1/2} HcontourOf h α β n`，两线共用 `min α β ≤ Re s ≤ c` 上的 (3.9) |
| `cpow_neg_half_eq_inv_sqrt` | `n^{-1/2} = (√n)⁻¹`（接 `slotCoeff`） |
| **`P_block_contour_eq_quadForm`** | 端到端：P 块的字符平均 `= quadForm M (HcontourOf h α β) (charFactorNat N)` |

#### D.6 已完成（Round 149）：`PNQuadFormIdentity` 的量词

`Operator.lean` 的签名已改为

```lean
def PNQuadFormIdentity (N M : ℕ) [NeZero N]
    (quad : ContourFun → ℂ) (H : ContourFun → ℕ → ℂ) : Prop :=
  ∀ h : ContourFun, quad h = quadForm M (H h) (charFactorNat N)
```

理由：`H(n) = ∫_Γ n^{-s}h(s)/(1+s)|ds|` 依赖 `h`，P 块是 `h` 的二次型；旧版 `H : ℕ → ℂ`
使右端与 `h` 无关，而左端是二次的，命题对任何非退化的轮廓功能都为假。
`PN_collapse` 与 `T_quadForm_vanishes` 随之改为 `H : ContourFun → ℕ → ℂ`、`H h m`。
仓库内无其它使用者（只有 `audit_all.lean` 按名字打印公理），改动无外溢。

#### D.7 已完成（Round 150）：带限测试函数类

`BandTest.lean`。`ContourTruncation.HlineOf_eq_zero_of_band` 取「`t ↦ h(σ+it)` 可积」
与「`FourierSupported Ξ`」为假设；本模块给出一个**具体的全纯类**并证明这两条：

取 `Ψ` 光滑、紧支、支撑在 `bandRadius Ξ = Ξ/(2π)` 内，令

```lean
noncomputable def holBand (Ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ ξ, Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s)
```

| 声明 | 内容 |
|---|---|
| `holBand_line_eq_fourierInv` | 竖线限制 `holBand Ψ (σ+it)` 等于 `𝓕⁻ (ξ ↦ Ψ ξ e^{2πξσ})` |
| `holBand_integrable_line` | 该限制可积（Schwartz 密度的反演变换） |
| `holBand_fourierSupported_line` | 该限制的频率支撑在 `[-Ξ, Ξ]` |
| **`holBand_differentiableAt` / `holBand_differentiableOn`** | **`holBand Ψ` 整函数**（参数积分求导，主导函数 `2π|ξ|‖Ψ ξ‖e^{2π|ξ|(‖s₀‖+1)}`） |
| **`holBand_HlineOf_eq_zero`** | 收口：`e^Ξ < n ⇒ HlineOf (holBand Ψ) α n = 0` |

第二条证明里有一个必须注意的约定：`lineFourier` 用 `e^{-iηt}`，Mathlib 的 `𝓕` 用
`e^{-2πiηt}`，所以密度要支撑在 `bandRadius Ξ` 内才能给出 `FourierSupported Ξ`。这一点
与 `BandLimitedContour.bandRadius` 一致。

#### D.8 D 侧与 K 侧的精确状态

**D 侧：论文层面的恒等式已证，缺的是接口。** `H0Seven12Diag.seven5_double_contour_eq`
（Lemma 7.2）证明

```
doubleContourDN N Φ σ = Ddiag N Φ = ∑'_n diagCoeff N n · n⁻¹ · Φ(n/N)²
```

即在窗口函数 `Φ` 的类上，D 块的双围道积分等于对角和——这正是论文的 D 块结论，且不依赖
任何未证假设。`T_quadForm_vanishes` 的 `hD` 是**另一套接口**：它要求 `TquadForm`
（`ContourFun` 上的二次型，带 `conj`、两条线、任意 `H`）的 D 部分等于对角和。
把两者对齐需要：共轭约定（`conj ∘ DN`）、两线相加、以及把 `H(n)` 识别为 `mellin Φ`。
这是**接口重构**，不是缺失的定理；重构之前 `hD` 只能作为假设。第 1 层已在 §三.D.9 落地。

#### D.9 本轮完成（Round 151）：D 块的围道语言接口（A 案第 1 层）

接口重构选了 **A 案**：保留 `T_quadForm_vanishes` 的抽象形式（它是 Corollary 3.3 的
线性代数装配，`hD` 是它的假设槽），另加一条 `ContourFun` 版的 D 恒等式来供料。
B 案（把 `T_quadForm_vanishes` 改写成 `doubleContourDN`/`Ddiag` 表述）被否，理由：

1. `doubleContourDN` 要求 `Φ` 是 `C⁷` 且支撑在 `(1/3+r, 2/3-r)`，而带限类 `holBand` 是
   整函数、无紧支撑（只有 Fourier 支撑）；绑上去会让终装定理对 `holBand` 失效。
2. `TquadForm` 的核把 `P`/`D`/`K` 焊在一起，`quadD` 无法写成
   `TquadForm N (fun s z => -DN N (s+z))`；拆开要 `hadd` 所依赖的可积性（Li–Liu Prop 5.3），
   所以 B 不消桥，只把义务从「显式假设」挪到「定义层等式」。
3. 归一化不同（`doubleContourDN` 无 Hardy 权、有 `N^{s+z}`）。

新模块 `ContourDBlock.lean`：

| 声明 | 内容 |
|---|---|
| `Dkernel` | `-D_N(s+z)/((1+s)(1+z))`，与 `Operator.kernel` 同归一化 |
| `diagCoeff_cast` | `diagCoeff N n` 的 `ℂ` 形式 = `Λ(n)²[n 与 N 互素]` |
| `Dkernel_eq_tsum` | 核的逐点 Dirichlet 展开（`DN_eq_tsum_nat` 提进 Hardy 权） |
| **`Dapply` / `DquadForm`** | D 块的 `Tapply`/`TquadForm` 同形版本：两条线、同权、同外层共轭；`DquadForm N α β` 就是 `hD` 的 `quadD` 实例 |
| `Dbilinear` | 单线、无外层共轭的双线性核（论文 Lemma 7.2 计算的对象） |
| **`Dkernel_mul_window`** | 逐点吸收：取 `h(t)=(1+σ+it)N^{σ+it}mellinΦ(σ+it)`，则 D 核被积式 `= -diagIntegrand` |
| **`Dbilinear_eq_neg_doubleContourDN`** | 于是 `Dbilinear = -(2π)² · doubleContourDN`（`(2πi)^{-2}` 的逆） |
| **`Dbilinear_eq_diag`** | 接 `seven5_double_contour_eq`：`Dbilinear = -(2π)² Ddiag` |
| **`Dbilinear_eq_diagSum`** | 对角形状：`= -∑_n Λ(n)²/n · (2πΦ(n/N))²`，即 `H(n)=2πΦ(n/N)` 时的 `hD` 右端 |

**本轮只做第 1 层，D 侧仍差一步。** `DquadForm` 对外层积分取了共轭，`Dbilinear` 没有；
把两者对齐需要竖线上的对称性 `conj ∫ n^{-s}h = ∫ n^{-conj s}h`（对实数据窗口成立，但
在形式陈述里是一条真假设）。这一步（第 2 层）连同 `H(n)` 的一般识别，是把 `hD` 从假设
变成定理所剩的全部；其余（Dirichlet 展开、权吸收、与 Lemma 7.2 的对接）已无条件闭合。

#### D.10 本轮完成（Round 152）：向量化前的关键修正 + `D` 作用的 Dirichlet 展开

**首先是一个必须单独记的正确性修正。** `Operator.lean` 里的

```lean
  ∫ t : ℝ, kernel … * h.1 t
    + ∫ t : ℝ, kernel … * h.2 t
```

在 Lean 里**不是**两个积分相加：`∫` 的 body 向右贪婪，它被解析成
`∫ t, (kernel … * h.1 t + ∫ t', …)`，即**一个积分**，而被加的第二项是常数。
所以 `Tapply`/`TquadForm`/`Papply`（以及本轮 Round 151 新写的 `Dapply`/`DquadForm`）
此前都不是「两线之和」。这些对象此前只出现在假设里（`hD`/`hadd`/`KNVanishes`），
没有任何已证定理依赖其取值，故一直没暴露。现已全部加上显式括号修正为两线之和，
并用 `rfl` 断言钉住（`ContourDMirror` 的回归检查）：

```lean
example … : TquadForm N K α β h
    = (∫ t, …) + (∫ t, …) := rfl
```

这是语义修正，不是等价变形：`∫ t, (f t + c)` 与 `∫ f + c` 在无穷测度上不能随意互换
（`integral_add` 要求两个被积函数都可积，而常数函数在 `volume` 上不可积）。

**其次是第 2 层的第一步：`D` 作用展开成 Dirichlet 级数。** 新模块 `ContourDMirror.lean`：

| 声明 | 内容 |
|---|---|
| `HlineAt` / `HcontourAt` | 线泛函 `H_σ(n)=∫_t n^{-(σ+it)}g(t)/(1+σ+it)dt` 与两线之和；`HlineAt_eq_HlineOf` 说明它与 `ContourShiftMellin.HlineOf` 一致（`rfl`） |
| `MirrorContour` | 论文 `Γ_N` 上的配对 `h.2 = conj ∘ h.1` |
| `RealContour` | 轮廓泛函为实的测试类（论文里 `H(n)=2πΦ(n/N)` 是真的，由 Mellin 反演给出） |
| `Dkernel_mul_eq_tsum_gen` / `Dkernel_mul_eq_tsum` | 核的逐点展开 `D_N(s+z)=Σ_n Λ²n^{-1-s-z}`（拆 `n^{-(1+s)}·n^{-z}`） |
| `norm_dLineTerm_le` | 逐项界 `≤ (C/‖1+s‖)·Λ(n)²n^{-1-Re s}·(1+\|t\|)^{-2}`（用 `n^{-σ}≤1`，需 `σ≥0`） |
| `integrable_dLineTerm` / `summable_integral_norm_dLineTerm` / `summable_integral_dLineTerm` | 可积性 + 主导函数可和（归约到 `summable_DNmajorant`） |
| **`Dapply_line_eq_tsum`** | 单线：`∫_t D_N(s,σ+it)g(t)dt = -Σ_n Λ(n)²[n⊥N]n^{-(1+s)}/(1+s)·H_σ(n)` |
| **`Dapply_eq_tsum`** | 两线：`Dapply N α β s h = Σ_n -(Λ²n^{-(1+s)}/(1+s))·H(n)`，`H=HcontourAt h α β` |

全部无条件：两次换序都是 `integral_tsum_of_summable_integral_norm`，主导项由数据二次衰减
与 `Σ Λ(n)²n^{-1-σ}` 的收敛给出。

**第 2 层剩余一步**：外层 `conj` 的换序。按定义
`DquadForm = ∫_τ conj(Dapply(α+iτ))h.1τ + ∫_τ conj(Dapply(β+iτ))h.2τ`，
把它展开后得到的是

```
DquadForm = -Σ_n Λ(n)²/n · conj(H(n)) · conj(H'(n)),
```

其中 `H'` 是「共轭数据」线泛函 `H_σ(conj ∘ h_σ)`。要把 `conj(H')` 变成 `conj(H)`
（从而得到 `hD` 要求的 `Σ Λ²/n·H·conj H`）需要 `RealContour`；**镜像配对本身不蕴含
这一点**，这一点在推导里是明确的（`MirrorContour` 只决定第二线取共轭数据，不决定
线泛函取实值）。这也是下一轮唯一要做的事。

#### D.11 本轮（Round 153）：外层共轭已证；`RealContour` 在自然窗口类上**不成立**

**① 已完成（无条件）**：`ContourDMirror.lean` 新增

| 声明 | 内容 |
|---|---|
| `dSummand` / `Dapply_eq_tsum_summand` | 把 `Dapply` 写成 `∑' n, -(Λ²n^{-(1+s)}/(1+s))·H(n)` |
| `dOuterTerm` / `norm_dOuterTerm_le` / `continuous_dOuterTerm` / `integrable_dOuterTerm` / `summable_integral_norm_dOuterTerm` / `summable_integral_dOuterTerm` | 外层被积项的界、连续、可积、可和 |
| `integral_conj_cpow_eq` | `∫ conj(n^{-(1+σ+iτ)})g/(conj(1+σ+iτ)) = n⁻¹·conj(H_σ(conj∘g)(n))` |
| `integral_dOuterTerm_eq` | 逐项求值 |
| **`DquadForm_eq_tsum`** | **`DquadForm = -∑' n, Λ(n)²/n · conj(H(n)) · conj(H'(n))`**，`H = HcontourAt`、`H' = HconjAt` |
| **`Dblock_eq_diagSum`** | 在 `RealContour`（即 `conj(H') = H`）下，`-DquadForm = ∑' n Λ(n)²/n · H(n) · conj(H(n))`——正是 `hD` 的右端 |

**② 未能完成，而且不是「还没做」，是这个命题在自然窗口类上是假的。**

`RealContour` 要求 `conj(H') = H`。取论文的自然数据
`g_σ(t) = (1+σ+it)N^{σ+it}mellinΦ(σ+it)`（`Φ` 实），则

```
H_σ(g)(n)  = 2π Φ(n/N)                                  （Mellin 反演，实）
conj(H_σ(conj∘g))(n) = ∫_t n^{-σ+it} N^{σ+it} mellinΦ(σ+it) · (1+σ+it)/(1+σ-it) dt
```

第二个积分比第一个多了一个**相位因子** `(1+σ+it)/(1+σ-it) = e^{2i·arctan(t/(1+σ))}`，
它只在 `t=0` 处等于 1。于是 `conj(H') ≠ H`，除非 `Φ` 的数据恰好让这个相位积分消失
（一般不会）。也就是说：**在这个 `TquadForm` 约定下（核取共轭、`h` 不取共轭），
D 块的值是 `-Σ Λ²/n·(conj H)²`，而不是 `-Σ Λ²/n·|H|²`。**

根子在约定：论文的二次型是 `∫∫ K(s,z) h(s) conj(h(z))`（第二槽取 `h` 的共轭），
而 `TquadForm` 是 `Σ_L ∫ conj((Th)(s_L)) h(s_L)`，等于论文那个量的**共轭**。两者在
`h` 非实时给出不同的 D 块值。要修只有两条路，且都要动定义/约定，属于需要拍板的决定：

1. **改第二槽的约定**：把 `h.2` 定义成 `conj ∘ h`（`MirrorContour` 已经是这个），
   并让 `Dapply` 的第二槽用 `1/(1+conj z)`（即权也取共轭）。这样 `conj(H')=H` 自动成立，
   `hD` 可直接由 `Dblock_eq_diagSum` 得到。
2. **改 `hD` 的右端**：承认 D 块就是 `Σ Λ²/n·conj(H)conj(H')`，把 `T_quadForm_vanishes`
   的 `hD` 换成这个形状（此时 `PN_collapse` 那边也要相应换成 `conj H` 的平方，P 块与
   D 块的对比才一致）。

在拍板之前，`RealContour` 保持为一个**显式的类**（不假设它非空），`hD` 仍作为假设使用。

#### D.12 本轮（Round 154）：约定改成 `conj z`，`hD` 成为定理

Round 153 的结论是 `RealContour` 在自然数据上为假，根因在约定。本轮按方案 1 改了约定，
并把 `hD` 证成定理。

**约定的改动（`Operator.lean` / `ContourDBlock.lean`）。** `Operator.kernel` 的第二槽
现在按论文写 `E_N(s, conj z)/((1+s)(1+conj z))`：

```lean
noncomputable def kernel (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  (PN N s (starRingEnd ℂ z) - DN N (s + starRingEnd ℂ z) - K s (starRingEnd ℂ z))
    / ((1 + s) * (1 + starRingEnd ℂ z))
```

`ContourDBlock` 里保留 `Dkernel`（无共轭，Lemma 7.2 / `Dbilinear` 用），新增
`DkernelC`（第二槽带 `conj z`），`Dapply`/`DquadForm` 改用 `DkernelC`，与
`Tapply`/`TquadForm` 保持同形。没有任何已证定理依赖 `kernel`/`Tapply`/`TquadForm`
的取值（它们只出现在 `hD`/`hadd`/`KNVanishes` 这些假设里），所以改动无外溢。

**结论（全部无条件）。** `ContourDMirror.lean` 重写为新约定下的版本：

| 声明 | 内容 |
|---|---|
| `KAt` / `KcontourAt` | 共轭数据线泛函 `K_σ(n)=conj(H_σ(conj∘g)(n))` 与两线之和 |
| `integral_conj_line_eq` | `∫ n^{-conj(σ+it)}g/(1+conj(σ+it)) = K_σ(n)`（第二槽的 `conj z` 的直接后果） |
| `Dapply_line_eq_tsum` / `Dapply_eq_tsum` | `Dapply = Σ_n -(Λ²n^{-(1+s)}/(1+s))·K(n)` |
| **`DquadForm_eq_tsum`** | **`DquadForm = -∑'_n Λ(n)²/n · K(n)·conj(K(n))`** —— 是模方，**无实值假设** |
| `integrable_conj` / `FourierSupported_conj` / `KAt_eq_zero_of_band` / `KcontourAt_eq_zero_of_band` | 带限截断（`conj` 保持可积性与频率支撑） |
| **`hD_of_band`** | `-DquadForm = ∑_{1≤m≤M,(m,N)=1} Λ(m)²/m·K(m)·conj(K(m))` |
| **`hD_holds`** | `hD` 的 `∀ h` 版本，形状与 `Operator.T_quadForm_vanishes` 的 `hD` 完全一致（`quadD := fun h => -DquadForm N α β h`，`H := fun h m => KcontourAt h α β m`） |

于是 `RealContour` 与 `MirrorContour` 都不再需要（前者被删，后者保留为注释性定义）：
共轭已经由核的第二槽承担。

**为什么这次是模方。** 外层 `conj` 作用在 `Dapply` 上，把 `n^{-(1+s)}` 变成
`n^{-1}·n^{-conj s}`；而 `∫ n^{-conj s}g/(1+conj s) = conj(H_σ(conj∘g))`，
所以两项配成 `conj(K)·K`。

**K 侧：对象已定义，定理 3.2 未证。** 本轮补上 `KModel.lean`：

```lean
noncomputable def KN (N : ℕ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * SN N (s + z) * Kminus s z      -- 论文 (2.11)

noncomputable def KquadForm (N : ℕ) [NeZero N] (α β : ℝ) (h : ContourFun) : ℂ :=
  TquadForm N (fun s z => KN N s z) α β h
```

于是 `KNVanishes` 不再是关于任意泛函的断言，而是关于具体 `KquadForm` 的断言
（`KquadForm_vanishes_iff`）。已有的输入：`Kminus`（(2.9)）、`Kminus_comm`、
**Lemma 4.1 `KBlock.signed_sum_eq_Kminus`**（三条 Beta 恒等式
`beta_identity_first/second/third` 的合成）。仍缺：定理 3.2 的围道计算——把
`K_N` 沿 `Γ_N` 的双围道积分化为三条 Beta 积分之和并证明其为零（需要 Prop 4.4/4.5 的
模型延拓）。这是论文的 K 块黑箱，未被形式化。


#### D.13 本轮推进（Rounds 155–160）：类限制装配、`hadd` 与最终装配骨架

在 Round 154 的 `hD` 定理之后，把 P 侧接口、量词修正、`hadd` 与最终装配全部接上：

| 模块 | 关键声明 | 内容 |
|---|---|---|
| `ContourPBlock.lean` | `BandContour`、`Pslot`、`PquadForm`、`PquadForm_eq_quadForm` | 带限类；P 块二次型与 `quadForm M (HcontourAt h) (charFactorNat N)` 相等 |
| `ContourAssembly.lean` | `PNQuadFormIdentity_on_band`、`PN_collapse_on_band`、`hD_on_band`、`T_quad_zero_on_band` | 类限制版 P 恒等式/定理 3.1/D 块恒等式/推论 3.3 骨架，修正 `Operator` 的 ∀h 量词问题 |
| `ContourKernel.lean` | `TapplyKernel`、`TquadFormKernel`、`KernelIntegrable`、`TquadFormKernel_add` | 任意核两线作用/二次型、可积性包、二次型对核的可加性 |
| `ContourKernelBlocks.lean` | `Pkernel`、`Kkernel`、`KquadFormBlock`、`hadd_holds` | 核三块逐点拆分 + `hadd`（条件为三块 `KernelIntegrable`） |
| `ContourFinal.lean` | `T_N_quadForm_vanishes_on_band`、`_D`、`_PD`、`_PDI` | 最终装配：带限类上 `TquadForm N KN = 0`；`_D` 卸 D 块可积性，`_PD` 再卸 P 块 Fubini 识别（用 `lineReal`），`_PDI` 再卸 P 块可积性——只剩 K 块两个输入 |
| `ContourIntegrableP.lean` | `kernelIntegrable_Pkernel`、`kernelIntegrable_Pkernel_forall` | **P 块 `KernelIntegrable` 已证**（用法同 D 块，仅需 (3.9) 增长界 + 二次衰减） |
| `ContourIntegrableD.lean` | `kernelIntegrable_DkernelC`、`kernelIntegrable_DkernelC_forall` | **D 块 `KernelIntegrable` 已无条件证明**（Round 161） |
| `KModelVacuity.lean` | `SN_eq_zero_of_re_le_one`、`KN_eq_zero_of_re_le_one`、`Kkernel_eq_zero_on_contour` | K 模型在围道上的空洞性证据（见 §D.14） |
| `ContourPIdent.lean` / `ContourPIdentBand.lean` | `TquadFormKernel_Pkernel_eq_PquadForm_conj`、`_of_band`、`integrable_gchi_mul_conj_line_alpha/beta` | P 块双线积分 Fubini 识别：一般情形等于 `PquadForm (conjContour h)`；实值线数据（`BandContour.lineReal`）下等于 `PquadForm h`；以及 `gchi` 线积分的可积性 |

**约定修正（重要）**：`Operator.kernel` 的 P 槽由 `PN N s (conj z)` 改为 `PN N s z`——
因为 `PN` 已把共轭内置于第二变量（`PN N s z = P_N(s, \bar z)`），第二槽取论文的 `z`
时 P 槽必须是 `PN N s z`。K 槽 `K s (conj z)`（模型 `KN` 的第二变量是未共轭的 z）与
D 槽 `DN N (s + conj z)` 不变。无已证定理依赖 `kernel` 取值，改动无外溢。

**剩余缺口（与 §三.D.8 一致，现已全部显式化）**：
1. `KernelIntegrable`：**D 块已证**（`ContourIntegrableD.kernelIntegrable_DkernelC_forall`）、**P 块已证**（`ContourIntegrableP.kernelIntegrable_Pkernel_forall`），均仅需 (3.9) 增长界与二次衰减，无额外假设；K 块仍待；
2. ~~P 块 Fubini 识别~~ **已证**（Round 162：一般情形 `= PquadForm (conjContour h)`；实值线数据下 `= PquadForm h`，即 `BandContour.lineReal` 情形）；
3. 定理 3.2（K 块消失，`KquadFormBlock = 0`）；
4. 把上述输入全部证掉后，`ContourFinal.T_N_quadForm_vanishes_on_band` 即给出无条件的
   推论 3.3（带限类上 `T_N` 的二次型为零）。


#### D.14 K 块（定理 3.2）的核验结论（Round 161，重要，防止伪装完成）

对 K 块做了独立核查（读 Li–Liu 原文 (2.9)–(2.12) 与 Prop 4.4/4.5、仓库全部 K/Beta 模块），结论如下：

1. **当前定义的 `KModel.KN` 在围道上是空洞的。** `SN` 是 `tsum_k singularSeries(kN)·k^{-w}`；
   `singularSeries(kN) ≥ 2C₂ > 0`，故 `Re w ≤ 1` 时该级数**不可和**，Lean 的 `tsum` 取 `0`。
   围道上 `Re(s+conj z) = σ+τ ≤ 1/4`，于是 `KN = 0`、`Kkernel = 0`、`KquadFormBlock = 0`
   ——但这是**定义退化导致的空洞为零**，不是 Li–Liu 的定理 3.2。已形式化为
   `KModelVacuity.SN_eq_zero_of_re_le_one` / `KN_eq_zero_of_re_le_one` /
   `Kkernel_eq_zero_on_contour`。**禁止**用这些引理关闭 `hKvan`。
2. **忠实形式化需要先补定义**：`K_-` 的 Γ-商延拓 `KminusG`（当前 `Beta` 是 (0,1) 积分，
   在 Re≤0 处是 junk 值）、`S_N` 的 Euler 乘积延拓 `SNc = 𝔖(N)ζ(w)P_N(w)`、以及
   `KNc`（(2.12) 的 RHS）。仓库已有 `SN_eq_eulerProduct`（仅 Re w>1）、`KN212` 与
   `EN_differentiableAt_KN212` 等，可支撑 (2.11)=(2.12) 恒等式（Prop 4.4）的形式化。
3. **论文自身的 Thm 3.2 证明是 sketch 且有未闭合处**：Li–Liu (2.11)–(2.12) 后按
   `∑_k 𝔖(kN)(kN)^{-w}K_-` 展开并利用三个 Beta 积分的频率支撑；独立核查发现第三个 Beta 项
   在同时满足 `Re(s+z)>1` 与 `Re s<1/2` 的混合围道上无法得到两个尺度都 `≥ e^Ξ` 的表示，
   而论文声称的 `N²/2` 阈值推导（`A'=kN(x+kN)≥N²`）无法从 (2.9)–(4.2) 复现。
   论文投稿说明也承认此为 sketch（`docs/paper/投稿说明.md:24`）。
4. **结论**：`KNVanishes` 保持为**显式假设**（`ContourFinal.hKvan`），文档逐条记录；
   近期可做的真实增量是：K 模型延拓 + Prop 4.4 的 (2.11)=(2.12) 恒等式（独立于消失定理，
   是仓库中已知未闭合黑箱之一），以及把第一、二个 Beta 项的消失严格化。
   不应把定理 3.2 记为已完成，也不应把它作为“无条件化”的前提来宣称。


5. **Round 163：K 模型解析延拓与 Prop 4.4 已形式化。** 新增 `KModelContinuation.lean`：
   `KminusG`（Γ-商延拓）、`SNc = 𝔖(N)ζ(w)P_N(w)`、`KNc`、`KNc212`；
   `SN_eq_SNc`（`Re w>1`）、`KminusG_eq_Kminus`（Beta 收敛域 `Re s,Re z<1/2`）、
   `KminusG_Gamma_factorization`（Li–Liu (4.4)）、**`KNc_eq_212`（Prop 4.4 的 (2.11)=(2.12) 恒等式）**、
   `KNc_eq_KNc212`。
   诚实说明：由于 Lean 的 `Beta`/`tsum` 在非收敛区是 junk 值（`0/0=0`、不可和取 0），
   这些恒等式需排除 `s=1/2`、`z=1/2` 等点；且 `Kminus`（(0,1) 积分）只在 `Re s,Re z<1/2`
   与 Γ-商一致，而 `SN` 的 Euler 乘积只在 `Re(s+z)>1` 收敛，两区域不相交
   （`betaRegion_disjoint`）——因此忠实模型必须用 `KNc`/`KNc212`，不能直接用 `Kminus` 做围道平移。
6. **Round 165 追加**：实数尺度带限消失已证（`BandVanishingReal.Hweighted_real_eq_zero`：`∫ A^{-(σ+it)}g/(1+σ+it)=0`（`A ≥ e^Ξ`），含 `A=x·n` 与两线版本），这是 K 块三 Beta 项分析（P3）的基础工具。
7. **Round 167/169：独立数学评估结论——定理 3.2 的证明无效、定理未证明（无可信反例）**（详见 `docs/K-BLOCK-STATUS.md` §六 与 `docs/archive/K-block-Thm32-analysis.md`）：(a) 证明在 `Re w≤1/4` 处使用了只在 `Re w>1` 收敛的 `S_N` Dirichlet 级数；(b) `N²/2` 阈值是 `kN` 因子笔误，正确形式计数给出 `e^Ξ≤N/2`；(c) 第三 Beta 项本质障碍；(d) 正确 Euler 乘积/eta 延拓的尺度 `Nnm/2^{j+1}` 无下界、趋于 0，故「尺度截断」机制不存在；(e) 数值：Round 169 的旧 eta 数值因 `c_l` 系数 bug 无效；Round 171 修正后（`scripts/kblock_tail_rigorous.py`，Abel 正则化严格化）在 N=3000、e^W≤54.6 给出严格上界 `|⟨K_N h,h⟩| ≤ 1.2e−6…9.2e−5`（区间含零，支持但未证明 `N/2` 版本）；Round 170 的带边反例 `v_N`（`e^Ξ=2N/3<N²/2`，K 块值 `−c_φ𝔖(N)≠0`）则**否定 `N²/2` 版本**。**Round 170：N²/2 版本已被显式反例否定（Li–Liu 的 `v_N`，`e^Ξ=2N/3<N²/2`，K 块值 `−c_φ𝔖(N)≠0`，四线数值确认到 5e−5，见 `docs/archive/K-block-special-tests.md`）；论文 Theorem 3.2、摘要 `N²/2` 句与 Remark 3.5 必须撤回。`e^Ξ<N/2` 版本仍开放，`hKvan` 在 `BandContour`（蕴含 `e^Ξ<N/2`）下保持显式假设，不得宣称无条件推论 3.3。**

#### D.15 K 块最终状态（2026-12-06）：N/2 阈值已证明，论文已更新

**数学结论（完整证明见 `docs/archive/K-block-N2-attack-v2.md`，referee 核验见 `docs/archive/K-block-referee-report.md`）**：

1. 对每个带限 `h`（复 `ĥ∈C_c^∞` 或带限 `H²(Γ_N)`），`⟨K_N h,h⟩ = Σ_{k≥1}𝔖(kN)F_h(kN)`，其中 `F_h=2Re I_1^h−I_3^h` 是半双线性单尺度 q-form，实值、`C^∞`、`supp F_h⊂[0,2e^Ξ]`、`∫F_h=0`；
2. 故 `e^Ξ≤N/2 ⇒ K=0`（每项 `F_h(kN)=0`），且阈值 `N/2` sharp（下带边集中 + `v_N`）；
3. 旧 `N²/2` 版本为假：Li–Liu 的 `v_N` 有 `e^Ξ=2N/3<N²/2` 但 K 值 `−c_φ𝔖(N)≠0`；
4. 外部输入仅为初等求和界与标准分析；Lemma A（eta-尺度恒等式）已在 v2 内重证。

**论文侧**：`docs/paper/main.tex` 已按 N/2 修订（摘要、Theorem 3.2、Remark 3.5、Corollary 3.3、Appendix `app:K`），并用 tectonic 编译通过。

**Lean 核验结果（提交 `e8a5ef4`）**

- 在 $0<α,β<1/2$ 且 $N≠0$ 时，`continuous_KkernelC_onLines` 给出核沿两条竖线的联合连续性。`kernelIntegrable_KkernelC` 从推论 3.3 的 `BandContour` 得到两条线上的可测性和可积性，再证明 `KernelIntegrable` 的全部六项。[可积性证明](../lean/paper/src/ContourIntegrableK.lean#L278)
- `KquadFormBlockC_vanishes_on_fourier_band` 证明在 $e^Ξ≤N/2$ 时 K 块消失。`T_Nc_vanishes_on_fourier_band` 在 $α≠β$、$0≤Ξ$ 和 $e^Ξ<N/2$ 时证明完整的延拓二次型消失，两条线上的 $L^2$ 输入可以独立。两个声明均已消去外部假设 `hIntK` 和 `hKvan`。[K 块与完整二次型的签名](../lean/paper/src/ContourFourierCollapse.lean#L14)
- 历史接口 `T_N_quadForm_vanishes_on_band_PDI` 仍显式接收这两个参数。使用论文的延拓核 `KNc` 时，完整的带限结论见 `T_Nc_vanishes_on_fourier_band`。[历史接口](../lean/paper/src/ContourFinal.lean#L122)

## 四、验收对照

| 验收项 | 状态 |
|---|---|
| 新模块入 lakefile roots | ✅ 18 个 `Lemma34*` 模块与全部 (d) 围道模块均已入 `roots`：`ContourShiftMellin/Gchi/Euler`、`ContourSingleSlot`、`ContourQuadForm`、`ContourTruncation`、`ContourDBlock`、`ContourDMirror`、`ContourPBlock`、`ContourAssembly`、`ContourKernel`、`ContourKernelBlocks`、`ContourFinal`、`BandTest`、`KModel` |
| 公理审计 | 实现上述围道定理的 `e8a5ef4` 通过全量构建（10,109 项）和审计（1,274 份报告、1,271 个声明、0 个意外公理）。 |
| (3.6)/(3.8)/(3.9) 终装定理、显式假设列出 | ✅ (3.6)/(3.8) 无残余；(3.9) 无残余（仅 §三.A/B 论文引用假设） |
| Thm 3.1/3.2 的围道平移 | `kernelIntegrable_KkernelC` 已证出六项可积性。K 块在 $e^Ξ≤N/2$ 时消失。完整延拓二次型在 $e^Ξ<N/2$ 及上述竖线和带限条件下消失。 |
| 文档同步 | ✅ 本文件 + PROGRESS/REMAINING/HANDOFF/lean/paper/README（Round 159 同步） |