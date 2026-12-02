# Lemma 3.4 当前状态与剩余假设（2026-12-02）

> 本文件是「把 Li–Liu Lemma 3.4 形式化完成」目标的阶段验收记录。
> 每一条都对应仓库里可核查的 Lean 声明；未完成项明确标注，不冒充完成。

## 一、已完成的 Lean 模块（全部 `lake build` + `audit_all.py` 通过）

| 模块 | 内容 |
|---|---|
| `Lemma34Hyp.lean` | `Zchi`、`echi`、`completedPrimitiveL`、`ZeroEnumeration`（(3.5) 条带计数）、`Lemma33Data`（(3.4) 零点展开 + Stirling） |
| `Lemma34ZeroCount.lean` | (3.5) ⇒ 全局零点计数 `#{γ : |γ|≤T} ≪ log N · T log T`（`zeroCountUpTo_le`） |
| `Lemma34Zchi.lean` | `Zchi_eq_logDeriv`：`Λ′/Λ(1/2+s) − Λ′/Λ(2) = Z_χ(s)`（由 (3.4)） |
| `Lemma34Identity.lean` | 分解 `Λ′/Λ`；**(3.8) 恒等式 `gchi_eq_lemma34`** |
| `Lemma34Growth.lean` | **(3.9) 组装定理 `gchi_growth_of_residual`**（显式假设 `Lemma34Residual`） |
| `Lemma34EchiBound.lean` | `‖e_χ(u)‖ ≤ log N/(√2−1)`（`norm_echi_le`），已从残余中移除 |
| `Lemma34LDerivTwo.lean` | `‖(L′/L)(2,χ)‖ ≤ Σ Λ(n)/n²`（`log_deriv_two_bound`），已从残余中移除 |
| `Lemma34ZeroTerm.lean` | (3.9) 逐项界 `norm_Zchi_term_le` |
| `Lemma34StripSum.lean` | 条带求和的部分分式恒等式与调和数上界 |

## 二、终装定理（显式假设）

1. **(3.6)**：`Zchi_eq_logDeriv`（`Lemma34Zchi.lean`）；
2. **(3.8)**：`gchi_eq_lemma34`（`Lemma34Identity.lean`），假设：`Lemma33Data`、`χ.Odd`、
   以及 Euler 因子关系 `heuler : (L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）；
3. **(3.9)**：`gchi_growth_of_residual`（`Lemma34Growth.lean`），假设：`Lemma33Data`、`χ.Odd`、
   `heuler`、`N≥2`，以及 **`Lemma34Residual.zero_sum_growth`**（唯一残余）。

## 三、剩余假设逐条（精确前置）

### A. `Lemma33Data`（论文引用 [7] 的标准结果，非本目标可证）

- `mittag_leffler`：completed 原特征 L 的 `(3.4)` 零点展开（Mittag-Leffler/Weierstrass 型）；
- `gamma_stirling`：`Γ′/Γ(3/4+s/2) − Γ′/Γ(3/2) = O_I(log(|t|+2))`（标准 Stirling）。
两者都是论文的引用内容（论文原文 “For the following results, see [7]”），形式化它们需要
Hadamard 因子分解与复 Stirling，Mathlib 均无现成设施（见 `docs/LEMMA34-FEASIBILITY.md`）。

### B. `heuler`（Euler 因子关系）

`(L′/L)(u,χ) = (L*′/L*)(u) + e_χ(u)`（`Re u > 1/2`）。由 `L(u,χ)=L*(u,χ*)∏_{p|N,p∤d}(1−χ*(p)p^{-u})`
与解析延拓得到；初等但需 imprimitive/primitive 的 L 函数恒等（Mathlib 尚无现成桥）。

### C. `zero_sum_growth`（唯一剩余分析估计）

`‖Z_χ(σ+it)‖ ≤ C_I log(N(T+2))(1+log(T+2))`，`T=|t|+2`。这是 (3.9) 的核心，
论文用 (3.5) + 单位条带分组 + 二进分组证明。当前已有：
- 逐项界 `norm_Zchi_term_le`（R10）；
- 条带求和代数骨架 `Lemma34StripSum`（R11）；
- 零点计数 `zeroCountUpTo_le`（R3）。
剩余 Lean 工作：
1. 把 `norm_Zchi_term_le` 对有限 `Finset ℤ` 求和，按单位条带 + 二进分组得上界；
2. 用 `summable_of_sum_le` 得 `Summable`，并用 `Real.tsum_le_of_sum_le` 得 `‖Z_χ‖` 的界；
3. 填入 `Lemma34Residual`（届时该结构为空，可删除）。

### D. (d) Thm 3.1/3.2 的围道平移

`Operator.lean` 中 `PNQuadFormIdentity`（148 行）与 `KNVanishes`（172 行）是**抽象命题**：
前者断言 `quad h = quadForm M H (charFactorNat N)`，即 Euler 乘积展开 + 围道平移后的
算术双和恒等式；后者断言 K 块为零。二者都不是由 Lemma 3.4 单独推出的：还需
1. `L′/L` 的 Dirichlet 级数展开（已有 `LogDerivEuler.logDerivEulerExpansion`）；
2. 竖线/矩形围道上的逐项积分与平移（需要 (3.9) 提供的增长界，以及 Mathlib 的
   Mellin/围道积分设施）；
3. 字符正交性与 `φ(N)` 平均。
当前仓库只在 `PN_collapse`、`T_quadForm_vanishes` 中以假设形式使用它们；
**诚实结论**：Thm 3.1/3.2 的围道平移本身尚未形式化（论文此步也未在 Lean 中实现），
(3.9) 只是它所需的增长输入之一。

## 四、验收对照

| 验收项 | 状态 |
|---|---|
| 新模块入 lakefile roots | ✅（9 个模块） |
| audit PASSED | ✅（726/724，越权公理 0） |
| (3.6)/(3.8)/(3.9) 终装定理、显式假设列出 | ✅ 前两项无残余；第三项仅余 `zero_sum_growth` |
| Thm 3.1/3.2 的围道平移从假设改为定理 | ⬜ 未完成，剩余前置见 §三.D |
| 文档同步 | ✅ 本文件 + PROGRESS/REMAINING/HANDOFF |

