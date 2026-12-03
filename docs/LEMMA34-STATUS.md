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

当前仓库只在 `PN_collapse`、`T_quadForm_vanishes` 中以假设形式使用它们；
**诚实结论**：Thm 3.1/3.2 的围道平移本身尚未形式化，(3.9) 只是它所需的增长输入之一。
下一步若要推进 (d)，前置为：先形式化竖线积分 `∫ L′/L` 的收敛与平移（需要 (3.9) 控制
远端衰减），再建立 Euler 乘积到双和的展开。

## 四、验收对照

| 验收项 | 状态 |
|---|---|
| 新模块入 lakefile roots | ✅（21 个 Lemma34* 模块） |
| audit PASSED | ✅（755/753，越权公理 0） |
| (3.6)/(3.8)/(3.9) 终装定理、显式假设列出 | ✅ (3.6)/(3.8) 无残余；(3.9) 无残余（仅 §三.A/B 论文引用假设） |
| Thm 3.1/3.2 的围道平移从假设改为定理 | ⬜ 未完成，剩余前置见 §三.D（与 Lemma 3.4 相互独立） |
| 文档同步 | ✅ 本文件 + PROGRESS/REMAINING/HANDOFF/交接 |
