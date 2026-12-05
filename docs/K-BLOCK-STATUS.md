# K 块（定理 3.2）状态报告

> 2026-12-05。本文件把「K 块（Li–Liu 定理 3.2 / `KNVanishes`）能否完成」的核查结果与
> 已完成的形式化成果集中记录，供验收与后续研究者使用。结论先行：**定理 3.2 本身仍未证，
> 且论文证明是 sketch 并存在未闭合处；不得把 K 块记为完成。**

## 一、对象

论文 `docs/paper/main.tex` 定理 3.2：设 `h` 的 `t`-频率支撑在 `[-Ξ,Ξ]` 且 `e^Ξ < N²/2`，
则 K 块配对 `⟨K_N h,h⟩ = 0`。其中（Li–Liu (2.9)–(2.12)）

```
K_-(s,z) = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z)
S_N(w)   = Σ_{k≥1} 𝔖(kN) k^{-w}
K_N(s,z) = N^{-s-z} S_N(s+z) K_-(s,z)                        (2.11)
         = 𝔖(N) (π/N)^{s+z} P_N(s+z) ζ(1-s-z) X_1(s) X_1(z) (2.12)
```

Lean 中 K 块二次型是 `ContourKernelBlocks.KquadFormBlock N α β h`（`TquadFormKernel` 在核
`Kkernel N s z = -KN N s (conj z)/((1+s)(1+conj z))` 上），最终装配在
`ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 中把 K 块作为两个显式输入 `hIntK`、`hKvan`。

## 二、已形式化（可核查）

| 内容 | 声明 | 文件 |
|---|---|---|
| `K_-` 定义与对称性 | `Kminus`, `Kminus_comm` | `Kminus.lean` |
| Lemma 4.1（三个 Beta 积分之和） | `KBlock.signed_sum_eq_Kminus`, `KBlock.Kminus_eq` | `KBlock.lean` |
| 三条 Beta 恒等式 | `beta_identity_first/second/third` | `Beta5.lean` / `BetaIdentity.lean` |
| Beta 半线与区间表示 | `beta_halfline`, `beta_halfline_scaled`, `integral_Ioo_beta` | `Beta5.lean` |
| `K_-` 一致有界 | `norm_Kminus_bdd`, `norm_Kminus_uniform` | `BetaBound2.lean` / `H0Seven12Full.lean` |
| `S_N` 的 Euler 乘积（`Re w>1`） | `SN_eq_eulerProduct` | `H0Seven12SN.lean` |
| `P_N(w)` 收敛/全纯 | `summable_PNprod_term`, `PNprod_differentiableAt` | `PNConv.lean` / `PNProdHol.lean` |
| (2.12) 的全纯性 | `KN212_differentiableAt` | `KN212.lean` |
| Γ 反射/倍乘公式 | Mathlib `Complex.Gamma_mul_Gamma_one_sub`, `Complex.Gamma_mul_Gamma_add_half` | Mathlib |
| K 模型解析延拓 | `KminusG`, `SNc`, `KNc`, `KNc212` | `KModelContinuation.lean` |
| `S_N` 与 Euler 乘积一致 | `SN_eq_SNc` | `KModelContinuation.lean` |
| `Γ`-商延拓与 `Kminus` 在 Beta 域一致 | `KminusG_eq_Kminus` | `KModelContinuation.lean` |
| Li–Liu (4.4) | `KminusG_Gamma_factorization` | `KModelContinuation.lean` |
| **Prop 4.4：(2.11)=(2.12)** | **`KNc_eq_212`, `KNc_eq_KNc212`** | `KModelContinuation.lean` |
| Beta 域与 Euler 域不相交（诚实障碍） | `betaRegion_disjoint` | `KModelContinuation.lean` |
| 实数尺度带限加权消失 | `Hweighted_real_eq_zero`, `Hweighted_real_mul_eq_zero`, `HcontourWeightedReal_eq_zero` | `BandVanishingReal.lean` |
| 当前 `KN` 在围道上的空洞性 | `SN_eq_zero_of_re_le_one`, `KN_eq_zero_of_re_le_one`, `Kkernel_eq_zero_on_contour` | `KModelVacuity.lean` |

## 三、两个必须先说清楚的陷阱

### 3.1 当前 `KModel.KN` 在围道上是空洞为零的

`SN` 是 `tsum`，而 `Re w ≤ 1` 时 `Σ_k 𝔖(kN)k^{-w}` 不可和（`𝔖(kN) ≥ 2C₂ > 0`）。Lean 对不可和
级数取 `tsum = 0`，而围道上 `Re(s+conj z) = σ+τ ≤ 1/4`，故 `KN = 0`、`Kkernel = 0`。
因此**不能**用 `KModelVacuity` 的引理关闭 `hKvan`；那是定义退化，不是定理 3.2。
忠实对象必须是 `KNc`/`KNc212`。

### 3.2 论文证明是 sketch，第三 Beta 项有未闭合处

论文把 `K_N` 展开为 `Σ_k 𝔖(kN)(kN)^{-w}K_-(s,w-s)`，再对三个 Beta 项应用分步恒等式
（`Hweighted_real_eq_zero` 的连续版本）得到消失。但：

1. 展开需要 `Re(s+z) > 1`（Euler 乘积收敛域），而三个 Beta 项的半线表示需要 `Re s, Re z < 1/2`
   （见 `betaRegion_disjoint`），围道平移必须在混合围道上做；
2. 前两个 Beta 项在混合围道上可化为两个尺度均 `≥ kN ≥ N` 的线泛函，`e^Ξ < N` 时消失；
   但第三项 `B(1/2-s,1/2-\bar z)` 经递推后得到的两个尺度是 `kN/(1+t)` 与 `t·kN/(1+t)`，
   可同时小于 `e^Ξ`，无法用“每项都消失”的机制处理；
3. 论文声称的 `N²/2` 阈值（`A' = kN(x+kN) ≥ N²`）未能从 (2.9)–(4.2) 复现；论文
   `docs/paper/投稿说明.md` 也承认该证明是 sketch。

结论：完成定理 3.2 需要**先补数学**（第三 Beta 项的处理或一个不同思路），这不是纯形式化
工作量。当前装配只需要 `e^Ξ < N/2`（`BandContour.expM` + `2M<N`），所以 `N²/2` 的阈值问题
不阻塞条件版推论 3.3。

## 四、若继续推进，建议的 Lean 路线（P4–P6）

1. **P4 混合围道平移**：把 K 块二次型的两条线中第二条移到 `Re z = c`（`1/2<c<3/2`、
   `c > 1-α`），使 `Re(s+z)>1` 可用 `SN` Euler 乘积；需要 `KNc`/`KN212` 在带内的全纯性与
   水平边衰减（`KN212.lean` 已给全纯性；增长界需用 ζ 的带内界与 Γ 的基本界）。
2. **P5 逐项展开与 Fubini**：在混合围道上把 `K_N` 展开为 `k`-级数并用可和性换序，
   得到每项三个 Beta 积分的双线积分。
3. **P6 前两项消失**：用 `bandContour` 的频率支撑与 `Hweighted_real_eq_zero`（已证）证明
   前两个 Beta 项在 `e^Ξ < N` 时为零；第三项按 3.2 的障碍要么找到新表示，要么单列
   `ThirdBetaVanishes` 假设并把定理 3.2 记为条件定理。

估计：P4+P5 约 12–20 个 Lean 轮次；P6 前两项 4–8 轮；第三项是研究风险。

## 五、验收边界

- `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 只剩 K 块两个输入，**不得**宣称无条件推论 3.3；
- 定理 3.2 / `KNVanishes` **未完成**；`hKvan` 是显式假设；
- 已完成的是：K 模型层（Lemma 4.1、Beta 恒等式、Euler 乘积、解析延拓、Prop 4.4）与
  实数尺度带限消失工具；这些是定理 3.2 形式化的必要基础，也是独立的可发布成果。
