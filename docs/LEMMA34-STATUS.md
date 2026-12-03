# Lemma 3.4 当前状态与剩余假设（2026-12-03 更新）

> 本文件是「把 Li–Liu Lemma 3.4 形式化完成」目标的验收记录。
> 每一条都对应仓库里可核查的 Lean 声明；未完成项明确标注，不冒充完成。

## 结论（先行）

Lemma 3.4 的三部分 **(3.6)、(3.8)、(3.9) 已全部在 Lean 中形式化**：

- (3.6) `Zchi_eq_logDeriv`：`Λ′/Λ(1/2+s) − Λ′/Λ(2) = Z_χ(s)`；
- (3.8) `gchi_eq_lemma34`：显式常数项的完整恒等式；
- (3.9) `gchi_growth`：**无残余假设**的 `log N · (1+log)` 增长界（本轮新增）。

剩余假设只有论文引用的标准结果 `Lemma33Data`（(3.4) Mittag-Leffler + Stirling）
与 Euler 因子关系 `heuler`，二者均在 §三 逐条记录。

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

## 二、终装定理（显式假设）

1. **(3.6)**：`Zchi_eq_logDeriv`（`Lemma34Zchi.lean`），假设：`Lemma33Data`、`0 < Re s`；
2. **(3.8)**：`gchi_eq_lemma34`（`Lemma34Identity.lean`），假设：`Lemma33Data`、`χ.Odd`、
   `heuler : (L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）、`0 < Re s`；
3. **(3.9)**：`gchi_growth`（`Lemma34ZeroGrowth.lean`），假设：`Lemma33Data`、`χ.Odd`、
   `heuler`、`N≥2`；**不再有 `zero_sum_growth` 或其它残余假设**。

注：`gchi_growth_of_residual` 仍保留在 `Lemma34Growth.lean` 中作为通用组装定理；
`lemma34_residual_holds` 证明其 `Lemma34Residual` 前提可无条件满足，因此
`gchi_growth` 直接调用两者即可（实现路径：`gchi_growth_of_residual H hχodd heuler hN
(lemma34_residual_holds Z)`）。

## 三、剩余假设逐条（精确前置）

### A. `Lemma33Data`（论文引用 [7] 的标准结果，非本目标可证）

- `mittag_leffler`：completed 原特征 L 的 `(3.4)` 零点展开（Mittag-Leffler/Weierstrass 型）；
- `gamma_stirling`：`Γ′/Γ(3/4+s/2) − Γ′/Γ(3/2) = O_I(log(|t|+2))`（标准 Stirling）。

两者都是论文的引用内容（原文 “For the following results, see [7]”），形式化它们需要
Hadamard 因子分解与复 Stirling，Mathlib 均无现成设施（见 `docs/LEMMA34-FEASIBILITY.md`）。

### B. `heuler`（Euler 因子关系）

`(L′/L)(u,χ) = (L*′/L*)(u) + e_χ(u)`（`Re u > 1/2`）。由
`L(u,χ)=L*(u,χ*)∏_{p|N,p∤d}(1−χ*(p)p^{-u})` 与解析延拓得到；初等但需
imprimitive/primitive 的 L 函数恒等（Mathlib 尚无现成桥）。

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

### D. (d) Thm 3.1/3.2 的围道平移（仍未形式化，与 Lemma 3.4 相互独立）

`Operator.lean` 中 `PNQuadFormIdentity`（148 行）与 `KNVanishes`（172 行）是**抽象命题**：
前者断言 `quad h = quadForm M H (charFactorNat N)`，即 Euler 乘积展开 + 围道平移后的
算术双和恒等式；后者断言 K 块为零。二者都不是由 Lemma 3.4 单独推出的：还需

1. `L′/L` 的 Dirichlet 级数展开（已有 `LogDerivEuler.logDerivEulerExpansion`）；
2. 竖线/矩形围道上的逐项积分与平移。现在 (3.9) 已可作为增长输入，但 Mathlib 尚无
   Mellin 反演/围道平移的现成设施，需要自建复分析积分层；
3. 字符正交性与 `φ(N)` 平均。

当前仓库只在 `PN_collapse`、`T_quadForm_vanishes` 中以假设形式使用它们。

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

#### D.7 仍未做（精确剩余）

1. **`h` 的带限前提要从 Schwartz 密度导出**：`HlineOf_eq_zero_of_band` 取
   `Integrable (t ↦ h(α+it))` 与 `FourierSupported Ξ (t ↦ h(α+it))` 为假设。
   `BandLimitedContour` 已能从「支撑在带内的 Schwartz 密度」导出这两条，但那是给
   单变量函数 `g` 的；要把它接到 `t ↦ h(α+it)` 上，需要说明 `h` 沿竖线的限制属于该类
   （即 `h` 是某个二维带限函数的解析延拓）。这是 Thm 3.1 最后一项解析输入。
2. **`D_N` 侧**：`T_quadForm_vanishes` 仍以 `hD` 为假设（`D_N` 的二次型等于同一对角和）。
3. **`K_N` 侧**：`KNVanishes` 仍是假设。

## 四、验收对照

| 验收项 | 状态 |
|---|---|
| 新模块入 lakefile roots | ✅（21 个 Lemma34* 模块） |
| audit PASSED | ✅（755/753，越权公理 0） |
| (3.6)/(3.8)/(3.9) 终装定理、显式假设列出 | ✅ (3.6)/(3.8) 无残余；(3.9) 无残余（仅 §三.A/B 论文引用假设） |
| Thm 3.1/3.2 的围道平移 | ✅ **P 块侧已闭**：单槽封口（Round 147）+ 正交性桥与二次型装配（Round 148）+ 带限截断与两线组合（Round 149）。`Γ×Γ` Fubini 不需要。`PNQuadFormIdentity` 量词已修正。剩余为 `h` 沿竖线的带限导出、`D_N`/`K_N` 假设，见 §三.D.7 |
| 文档同步 | ✅ 本文件 + PROGRESS/REMAINING/HANDOFF/交接 |
