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
| 当前 `KN` 在围道上的空洞性 | `not_summable_SN_of_re_le_one`, `SN_eq_zero_of_re_le_one`, `KN_eq_zero_of_re_le_one`, `Kkernel_eq_zero_on_contour` | `KModelVacuity.lean` |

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
## 六、独立数学评估（Round 167 / 修订于 Round 169）：定理 3.2 的证明无效，定理未证明（无可信反例）

对论文与 Li–Liu 原文做了独立核查（详细推导见 `docs/archive/K-block-Thm32-analysis.md`），结论：

1. **证明在收敛域外使用了 Dirichlet 级数（致命）。** `S_N(w)=Σ_k 𝔖(kN)k^{-w}` 只在
   `Re w>1` 收敛（Li–Liu (2.10)/Lemma 4.3），而围道 `Γ_N×Γ_N` 上
   `Re w=Re(s+āz)∈(0,1/4]`；围道上的模型是 (2.12) 的亚纯延拓，**不是**三个 Beta 积分之和。
   因此证明第一行在围道上不是恒等式，Fubini/截断无法修复。
2. **`N²/2` 阈值是因子 `kN` 的笔误。** 第三 Beta 项的两个尺度是 `x` 与 `kN−x`（和为 `kN`），
   不是 `x·kN` 与 `(kN−x)·kN`；正确的形式计数给出 `e^Ξ ≤ N/2`，而非 `N²/2`。
3. **第三 Beta 项是本质障碍。** 其两个尺度在 `kN<2e^Ξ` 时可同时小于 `e^Ξ`，
   不存在使两者都 `≥e^Ξ` 的表示。
4. **正确延拓（Euler 乘积 + eta 函数）没有尺度下界。** 用
   `ζ(w)=η(w)/(1−2^{1−w})` 与 `1/(1−2^{1−w})=−Σ_j 2^{(j+1)(w−1)}` 得到收敛表示，
   有效尺度 `A = Nnm/2^{j+1}` 随 `j→∞` 趋于 0 且无下界；论文声称的「每项支撑在
   `kN∈[N,N²]`」不成立，其机制不存在。所需的最弱引理（存在所有尺度 `≥cN` 的表示）
   被此计算否定。
5. ~~**数值证据（已撤回）：**~~ 下面的旧数值来自未收敛的 Toeplitz 直接求积，Round 169 的可复现 eta-尺度计算显示它们是 dt-混叠伪影，实际值与零一致；见 §八。旧记录保留如下： 直接对 (2.12) 的连续核在 `N=3000` 计算，取光滑紧支撑
   谱密度、支撑边 `e^W` 从 2.7 到 2697（均远小于 `N²/2=4.5×10⁶`），得到
   `<K_N h,h> ≈ −0.97, −2.96, −9.50, −23.9, −55.4`（非零、同号、随支撑增大）；
   dt 加密未完全收敛故精确值未认证，但非零的定性结论稳健。~~这同时波及推论 3.3~~（该推断基于已撤回的数值；定理 3.2 若成立则推论 3.3 的条件版不受影响；目前不能断言定理 3.2 为假）
   （带限类上 `T_N` 消失）：我们的装配已证明 `T_N = P+D+K` 且 `P+D` 精确相消，故
   `K` 非零即 `T_N` 非零。独立保留下来的只有定理 3.1（`P=D`）。

**结论**：任务 4（K 块/定理 3.2）**不能**以「补形式化」完成——它在论文中未被证明，且按
现有证据很可能是假的；任务 5 的最终装配保持条件的 `hKvan` 输入，不得宣称无条件推论 3.3。
建议的后续（数学，而非 Lean）：按 `docs/archive/K-block-Thm32-analysis.md` §4.3 的 eta-尺度
显式和做一维数值/严格反例，确认或否定定理 3.2，再决定论文如何修正（阈值、Remark 3.5、
摘要表述均需复核）。
## 七、勘误建议

给论文作者的勘误清单见 `docs/paper/K-block-erratum.md`：Theorem 3.2 的证明无效、
`N²/2` 阈值需改为（至多）`N/2` 的形式计数、Remark 3.5 的 sharpness 需撤回、
Corollary 3.3 受 K 非零影响；Theorem 3.1（`P=D`）独立保留。
## 八、Route A 结果（Round 169）：可复现 eta-尺度数值检查——旧非零结果撤回

按 `docs/archive/K-block-Thm32-analysis.md` §4.3/§7 的 eta-尺度一维展开实现了可复现脚本
`scripts/kblock_eta_check.py`（纯 Python + numpy，无 pip 依赖；`python3 scripts/kblock_eta_check.py --all`，约 70 秒）：

- 实现：C∞ 紧支撑 flat-top `ĥ`、精确 step 泛函 `L_x`、`I₁/I₃` 的高斯-勒让德求积、
  `c_l = Σ_{nm=l} (-1)^{n-1} b_m`（正确的 `P_N` 系数：`b_p=1/(p-2)`，非平方自由或含 2/p|N 的 `b_m=0`），
  以及 `⟨K_N h,h⟩ = -𝔖(N) Σ_j 2^{-(j+1)} Σ_l c_l F(Nl/2^{j+1})`, `F=2I₁−I₃`。
- 验证：单尺度恒等式逐项对照直接 2D 求积（B1,B2↔I₁，B3↔I₃）优于 1%；
  `c_l` 的 Dirichlet 检验 `Σ c_l l^{-w}=η(w)P_N(w)` 相对误差 4.7e-3 (w=1.5)、5.5e-4 (w=2)。
- 主结果（N=3000，全部 `e^W ≤ 54.6 ≪ N²/2`）：

| W (e^W) | ⟨K_N h,h⟩ | ‖h‖² | 比值 | j-尾估计 | 求积代理 | 判定 |
|---|---|---|---|---|---|---|
| 1.0 (2.72) | −3.72e−5 | 3.684 | −1.01e−5 | 1.06e−4 | 9.4e−4 | 与零一致 |
| 2.0 (7.39) | −1.29e−4 | 7.948 | −1.63e−5 | 2.82e−4 | 3.4e−3 | 与零一致 |
| 4.0 (54.6) | −2.81e−3 | 18.27 | −1.54e−4 | 5.29e−4 | 2.3e−2 | 与零一致 |

  关键对照：W=1 的 j-截断扫描 J=24,26,27,28 给出 −8.63e−5, −3.72e−5, −2.39e−5, −1.51e−5，
  幅度随截断增大而收缩，与精确值为零一致；64→96 节点求积仅改变 5.8e−7/8.6e−6。
- **结论：这次可复现计算没有给出任何 K 块非零的证据；先前 §六 第 5 条的 O(1) 非零值已撤回**
  （它们是未收敛直接求积的混叠伪影）。因此定理 3.2 **未被证伪**；能站得住的否定结论只有关于
  论文证明的：Dirichlet 级数在围道外使用、`N²/2` 是 `kN` 因子笔误、eta-尺度展开无下界。
  要判定定理本身，需要严格重求和 eta-尺度级数或更大 j/更严误差控制的数值计算（超出当前预算）。
