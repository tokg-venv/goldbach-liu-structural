# K 块（定理 3.2）状态报告

## 当前定理（2026-12-07）

在 $0<α,β<1/2$ 上，`kernelIntegrable_KkernelC_L2` 为两条独立的 $L^2$ 输入给出全部六项可积性，允许两条线重合。对 $e^Ξ≤N/2$ 的闭频带，K 块与完整剩余二次型均消失，包括等号端点。[可积性](../lean/paper/src/ContourIntegrableKTwo.lean) · [闭频带消失](../lean/paper/src/ContourClosedBand.lean)

在 Li–Liu 原始 Hardy 空间上，只要求角频率 $τ≥-c$ 即可得到精确阈值。对 $N≥4$ 与 $0<a<1/8$，压缩到该半直线后的剩余算子为零当且仅当 $e^c≤N/2$。Appendix K 第 3 项对任意光滑剖面统一成立的原点正则性是 C¹；在整个闭半轴上光滑当且仅当相应的加权矩为零。[原始算子的半直线定理](../lean/paper/src/LiLiuOneSided.lean) · [K3 判据](../lean/paper/src/KAppendixOriginProfile.lean) · [K1–K15 工作清单](formalization/APPK-CLOUD-HANDOFF.md)

## 2026-12-05 的历史核查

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
- 定理 3.2 的 `N²/2` 版本已被反例否定（§九），**不得**再作为定理使用；`e^Ξ<N/2` 版本仍开放，
  `hKvan` 在 `BandContour`（蕴含 `e^Ξ<N/2`）下是显式假设；
- 已完成的是：K 模型层（Lemma 4.1、Beta 恒等式、Euler 乘积、解析延拓、Prop 4.4）与
  实数尺度带限消失工具；这些是定理 3.2 形式化的必要基础，也是独立的可发布成果。
## 六、独立数学评估（Round 167 / 修订于 Round 169–170）：定理 3.2 的证明无效；N²/2 版本已被反例否定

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

**结论（Round 170 更新）**：任务 4（K 块/定理 3.2）**不能**以「补形式化」完成。
定理 3.2 的证明无效（上面 1–4 条），而且 **N²/2 阈值下的陈述本身已被显式反例否定**：
Li–Liu 的 Riesz 向量 `v_N` 满足 `e^Ξ = 2N/3 < N²/2`，但其 K 块二次型等于 `I_N(Φ) = −c_φ𝔖(N) ≠ 0`
（Li–Liu Lemma 7.2 + Theorem 7.1；见 §九）。因此论文的 Theorem 3.2、摘要中 `N²/2` 句、
Remark 3.5 的 sharpness 必须撤回。剩下的 `e^Ξ < N/2` 版本仍是开放的（反例只覆盖 `N/2 < e^Ξ < N²/2`），
所以 `hKvan` 对 `BandContour`（蕴含 `e^Ξ<N/2`）仍作为显式假设保留，本仓库的最终装配不能宣称无条件推论 3.3。
## 七、勘误建议

给论文作者的勘误清单见 `docs/paper/K-block-erratum.md`：Theorem 3.2（`N²/2` 版本）**为假，
必须撤回**（反例 `v_N`，见 §九）；摘要的 `N²/2` 句与 Remark 3.5 的 sharpness 同样撤回；
任何成立的阈值至多为 `log(2N/3)`，`N/2` 版本仍开放；Corollary 3.3 只在 `N/2` 范围内使用，
其状态不变（仍条件于开放陈述）；Theorem 3.1（`P=D`）独立保留。Li–Liu 的 Lemma 7.2/Theorem 7.1
与条件 Goldbach 结论不受影响。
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
- **结论（Round 171 更正）**：eta-尺度展开的**逐点核恒等式成立**；朴素逐项积分不成立（无绝对可积
  优函数、`j`-块绝对质量和为 `O(1)`），但**经 Abel 正则化后**的核交换与 `j`-级数收敛是严格的
  （`docs/archive/K-block-tail-rigorous.md` 的 Theorem 1），并给出显式 j-尾界。§八 旧数值错误的
  真正原因是 `c_l` 的**系数 bug**：对 `p>2,p∤N`，正确局部因子是 `c_{p^v}=1+1/(p−2)` 对**每个**
  `v≥1`（旧脚本在 `v=2` 用 `1/(p−2)`、`v≥3` 用 0）。修正后 Dirichlet 检验 `Σ c_l l^{−2}=η(2)P_N(2)`
  相对误差 1.2e−11。
- **修正后的严格数值结果**（`scripts/kblock_tail_rigorous.py --main`，N=3000）：

| W (e^W) | J | K^(J) | 严格尾界 | 区间 | 含零 |
|---|---|---|---|---|---|
| 1.0 (2.72) | 32 | 5.31e−08 | 3.12e−07 | [−1.04e−06, 1.15e−06] | 是 |
| 2.0 (7.39) | 30 | 5.96e−07 | 2.15e−06 | [−6.98e−06, 8.17e−06] | 是 |
| 4.0 (54.6) | 28 | 6.82e−06 | 2.43e−05 | [−7.87e−05, 9.23e−05] | 是 |

  部分和比值约 0.52（向 1/2 漂移），仿射外推 ~1e−14；带边扫描在 `e^W≈2000`（>N/2）给出
  `K≈−0.025, −0.54, −2.10`（`e^W` 到 8103），与 `v_N` 反例一致。
- **结论**：`e^Ξ<N/2` 的消失**数值上成立**（严格上界 1e−6…1e−4），但**未证明**；`N²/2` 版本
  已被 §九 的反例否定。真正有效的反例证据见 §九；eta 数值不再被当作“非证据”。
## 九、Round 170：N²/2 版本被显式反例否定（v_N）

详细推导见 `docs/archive/K-block-special-tests.md`，脚本 `scripts/kblock_special_tests.py`
（`python3 scripts/kblock_special_tests.py --quick`，约 40 秒）。

**反例**：取 Li–Liu 的 Riesz 向量 `v_N`（Li–Liu Prop. 7.4；`H²(Γ_N)` 中的向量）
```
v_N(s) = (1/√(2π)) ∫ ψ(τ) e^{sτ} dτ,  ψ(τ) = V(e^{−τ}/N)/(√(2π) w_{H,N}(τ)),
V(u) = Φ(u) − uΦ'(u),  supp V ⊂ [1/3, 2/3]
```
则 `supp_t v_N ⊂ [−log(2N/3), −log(N/3)]`，故 `Ξ = log(2N/3)`，`e^Ξ = 2N/3`。
对每个 `N > 4/3` 有 `2N/3 < N²/2`，所以 `v_N` 满足论文 Theorem 3.2 的全部假设；
但对模型核 `+K_N` 的二次型（即 Lean 的 `KquadFormBlock` 取负号另一侧）
```
⟨K_N v_N, v_N⟩_model = I_N(Φ) = −c_φ 𝔖(N) ≠ 0 ,
```
其中 `I_N(Φ)` 正是 Li–Liu Lemma 7.2 的模型积分；K 侧不需要 GRH（K_N 在带内无条件全纯，
二次型对核线性）。等价地，`T_N = P−D−K` 中 K 块的 `KquadFormBlock` 等于 `+c_φ𝔖(N) ≠ 0`。

**数值独立确认**（直接用论文定义 (2.12) 在 `Γ_N×Γ_N` 上做四线求积，不借助 Lemma 7.2）：

| N | e^Ξ=2N/3 | N²/2 | 直接四线值（K 块） | c_φ𝔖(N) | 相对差 |
|---|---|---|---|---|---|
| 3000 | 2000 | 4.5e6 | 0.3393163932 | 0.3393092116 | 2.1e−5 |
| 10000 | 6666.7 | 5.0e7 | 0.1696632573 | 0.1696546058 | 5.1e−5 |
| 30000 | 20000 | 4.5e8 | 0.3393236349 | 0.3393092116 | 4.3e−5 |

四个线对的贡献同号、量级相当（无灾难性相消）；虚部 <1e−17；`‖v_N‖²` 与 Li–Liu 的公式
相符到 1e−11。

**推论**：
1. Theorem 3.2 的 `N²/2` 阈值**为假**，摘要相应句子与 Remark 3.5 的 sharpness 必须撤回；
2. 任何成立的阈值至多为 `log(2N/3)`；`e^Ξ < N/2` 的版本仍未证明/未否定（本反例不覆盖它，
   因为 `2N/3 > N/2`），仍作为开放问题；
3. 论文的 K 块证明与 Li–Liu Lemma 7.2 的机制是**错误类比**：Li–Liu 的整数采样消失
   `H₀(k)=0 (k≥2)` 来自 `φ` 在 u 变量的紧支撑，不是 h 的 t-频率带限；
4. 早先 `scripts/kblock_eta_check.py` 的“与零一致”数值不能作为证据（非绝对收敛重排，
   逐项积分未证明），已在本报告 §八 更正；
5. Li–Liu 的 Lemma 7.2 / Theorem 7.1 与条件 Goldbach 结论不受影响；论文 Theorem 3.1（`P=D`）
   与 Corollary 3.3 的 `N/2` 条件版状态不变。
## 十、Round 172：阈值数值定位；N/2 以上已获严格非零认证

用修正后的 eta-尺度框架（`scripts/kblock_tail_rigorous.py`，N=3000，`α=1/log N, β=1/8`）
对 flat-top 带限剖面做阈值扫描（部分和 `K^(J)`，J 见括号）：

| e^W | 与 N/2=1500 之比 | K^(J) | 严格区间/尾界 | 含零？ |
|---|---|---|---|---|
| 2.7 | 0.002 | 5.31e−08 (J=32) | ±1.15e−6 | 是 |
| 20.1 | 0.013 | 1.85e−04 (J=22) | — | — |
| 148.4 | 0.10 | 4.55e−04 (J=22) | — | — |
| 1096.6 | 0.73 | 7.83e−04 (J=22) | — | — |
| 1480.3 | 0.987 | 2.32e−04 (J=24) | ±4.01e−3 | 是 |
| 1636.0 | 1.091 | 6.57e−04 (J=22) | ±1.41e−2 | 是 |
| 1808.0 | 1.205 | −3.47e−03 (J=22) | ±1.64e−2 | 是 |
| 1998.2 | 1.332 | −2.48e−02 (J=22) | **[−3.72e−2, −1.25e−2]** | **否（认证非零）** |
| 2981.0 | 1.99 | −5.40e−01 (J=22) | — | — |
| 8103.1 | 5.40 | −2.10e+00 (J=22) | — | — |

**结论**：

1. 当 `e^W < N/2`（本表 ≤1480）时部分和随 j 几何衰减，严格区间含零（N/2 以下数值上支持
   消失，但**未证明**）；
2. 当 `e^W > N/2` 时部分和收敛到非零值；在 `e^W = 1998.2 ≈ 1.33·(N/2)` 处，严格 Abel 尾界
   给出区间 `[−3.72e−2, −1.25e−2]`，**不含零——这是“N/2 以上 K 块非零”的机器认证数值证据**
   （flat-top 剖面，N=3000），与 Round 170 的 `v_N` 反例及 N/2 为候选阈值一致；
3. 转变发生在 `N/2` 附近（受 flat-top 边缘平滑影响，onset 约 1.1–1.3·N/2）；
   精确阈值是否恰为 `N/2` 仍是开放问题（`e^Ξ<N/2` 的证明见 §五/§八 的缺口）。
## 十一、Round 173：N/2 版本的候选证明（待独立核验，暂勿当作最终结论）

`kblock-n2-attack` 给出了一份完整的分析证明（`docs/archive/K-block-N2-attack.md`，
脚本 `scripts/kblock_n2_closed_form.py`），声称：

1. **精确闭式**：对每个带限 `h`（`ĥ∈C_c^∞([−Ξ,Ξ])`），
   ```
   ⟨K_N h,h⟩_model = Σ_{k≥1} 𝔖(kN) F(kN),
   F(A)=2I_1(A)−I_3(A),   supp F ⊂ [0,2e^Ξ],   ∫_0^∞ F(A)dA = 0.
   ```
   证明路线：eta-尺度恒等式（tail note Theorem 1，补上 Abel 因子的 Fubini 修复）→ 对 `Re w>1` 的
   Mellin 表示 → 把**和变量** `w=s+āz` 的围道从 `Re w<1` 移到 `Re w>1`，`ζ` 在 `w=1` 的极点由
   留数 `F̃(1)=∫F=0` 消去 → 在 `Re w>1` 上展开 `S_N(w)=Σ𝔖(kN)k^{−w}` 逐项 Mellin 反演。
2. **阈值**：若 `e^Ξ ≤ N/2`，则 `kN ≥ N ≥ 2e^Ξ`，故 `F(kN)=0` 对所有 `k≥1` 成立，于是
   `⟨K_N h,h⟩=0`——**此前开放的 N/2 版本（若证明成立）为真**。且阈值为 N/2（flat-top 在
   `e^Ξ>N/2` 时 `F(N)≠0`），`v_N` 在 `e^Ξ=2N/3` 给出 `F(N)=−c_φ`，闭式精确复现
   `−c_φ𝔖(N)`（Li–Liu Lemma 7.2）。
3. **数值支持**（脚本，N=3000）：`e^W≤1500=N/2` 时闭式恰为 0；`e^W=1998.2` 时闭式
   `−2.5474e−2`，落在 Round 172 的严格认证区间 `[−3.72e−2,−1.25e−2]`；`e^W=8103` 闭式
   `−2.1007` 与 eta 部分和一致；`∫F=−6.7e−15`；`F_fft` 与直接求积相符 1e−10；`v_N` 精确
   `−c_φ𝔖(N)`。
4. **待核验点**（已派独立 referee）：eta 恒等式的 Abel 修复细节；`ηP_N` 在 `Re w>0` 的
   全纯性/增长；跨 `Re w=1` 时水平边衰减（`F(0)≠0` 时 `F̃` 只有 `~1/w` 衰减，非快速衰减）；
   端点处 `F` 的光滑性；sharpness 的严格构造；以及 `C_c^∞` 带限剖面到一般 `L²` 带限向量的
   连续性论证。**在 referee 报告出来之前，不把 N/2 记为已证。**
5. 若核验通过，论文的正确修正不是“撤回 Theorem 3.2”，而是**把它重述为 N/2 阈值**
   （N²/2 版本仍为假）；Corollary 3.3 将不再条件于 K 块，而成为定理。
### 11.1 独立 referee 结论（Round 174，`docs/archive/K-block-referee-report.md`）

referee 逐项核验的结论：

| 项目 | 结论 | 说明 |
|---|---|---|
| T1 精确闭式 | **原陈述对复 `ĥ` 为假，修正后成立** | `F` 的定义把 `conj(ĥ)` 用在两个 `L` 因子上；复 `ĥ` 时 `ĥ→iĥ` 使 `F→−F`，而 q-form 是 Hermitian。修正：定义**半双线性**单尺度量 `F_h(A)`（两个线泛函 `L^∓` 的配对），对任意复 `h` 为实，且 `∫F_h=0`、`supp⊂[0,2e^Ξ]`；Lemma A–D 逐字适用。 |
| Lemma A（eta 恒等式修复） | **MINOR GAP（可修）** | ε-Abel 因子与围道控制正确；但 `Σ|c_l^ε|l^{−σ}≤η_ε(σ)P_N(σ)` 不成立（交错 vs 正项），且 `|inner_j^ε|≤C L_j log L_j` 在乘 `2^{−(j+1)}` 后不可和，故 j-级数的控制收敛未证。修法：用 tail note 的一致 Abel 界 `|inner_j^ε|≤C₁log(eL_j)(sup|F|+TV F)`（该界可用且可和）。 |
| Lemma B | **PROVED**（措辞需改） | Mellin 反演与 `(j,l)` 交换在 `1<c<1+log₂(1/ρ)` 成立；但 `F̃` 并非整函数（`F(0)≠0` 给出 `w=0` 极点），`c>1` 的线不经过它，故无影响。 |
| Lemma C（跨 `Re w=1`） | **PROVED**（给定 A,B,D） | `ηP_N` 在 `Re w>0` 全纯（`P_N=Σb_m m^{−w}`，`b_p=1/(p−2)`，对任意 `σ>0` 收敛）；`F̃` 在 `Re w≥c₀>0` 的竖带上**快速衰减**（`A=0` 的 IBP 边界项在 `Re w>0` 消失，`w=0` 极点不被跨过）；`w=1` 留数由 `F̃(1)=0` 消去；`c₁>1` 逐项反演绝对收敛。仅省略 ζ/P_N 的标准增长估计。 |
| Lemma D（`∫F=0`） | **PROVED** | 换元/Jacobi/Fubini/对称性正确，`∫F=2(J²/2)−J²=0`。 |
| Corollary 1 / 支撑 | **PROVED（给定 T1）** | `supp F⊂[0,2e^Ξ]`、`F(2e^Ξ)=0`；`kN≥N≥2e^Ξ` ⇒ 精确为 0（含端点）。 |
| Theorem 2 sharpness | **SERIOUS GAP（陈述为真）** | 原文只有 N=3000 单一剖面的数值；需严格证明。referee 给出路线：`N/2<e^Ξ<N` 用下带边集中（flat-top 支撑到 `e^Ξ`，`F(N)≠0` 由局部化），`e^Ξ≥2N/3` 用 `v_N` 的精确值 `−c_φ𝔖(N)`（注意 `2N/3<N`）。 |
| Prop. 5.1 / `v_N` | **PROVED** | `L_x=Φ(x/N)`、`I₁(N)=0`、`I₃(N)=c_φ`、`F(N)=−c_φ`，仅 `k=1` 项 ⇒ `−c_φ𝔖(N)`；与 Li–Liu 和直接四线求积一致。 |

**总体**：

- **T1 原陈述对复 `ĥ` 为假**，但**修正的半双线性版本成立**（对实 `ĥ` 即原文 T1）；
- **C1（`e^Ξ≤N/2 ⇒ K=0`）数学上为真**，但书面证明需按上面 4 项修复（复 `h`、Lemma A 控制、sharpness、`H²` 延拓）；
- **S1**：`v_N` 半边已严格证明；sharpness 为真但原文未证（可修）；未发现 N/2 的反例；
- 结论：**N/2 阈值在数学上已解决**，证明修复工作已委派（将产出 `K-block-N2-attack-v2.md`）。修复完成前，文档仍标注“待修复核验”，不把 Lean `hKvan` 视为已消去。
### 11.2 v2 修复版（Round 175，`docs/archive/K-block-N2-attack-v2.md`）

`kblock-n2-attack` 已按 referee 的 6 项要求完成修复（v2，670 行；v1 标记 SUPERSEDED；
`scripts/kblock_n2_closed_form.py` 更新，新增复 `ĥ` 与下带边 sharpness 数值检查）：

- **R1**：定义半双线性 `F_h`（`L^±`、`I_1^h`、`I_3^h=...`、`F_h=2Re I_1^h−I_3^h`），
  Prop. 1 证明它是单尺度 q-form、实值、`C^∞([0,∞))`、支集 `[0,2e^Ξ]`、`F_h(0)>0`、
  `∫F_h=0`、相位不变；复 `ĥ` 的 bug 已修（数值验证相位不变，v1 的双线性表达式则旋转）。
- **R2**：Lemma A(iii) 改用正的卷积界与一致 Abel 界 `C₁log(eL_j)(sup|F_h|+TV)`（可和），
  `ρ→1`、`ε→0` 的控制收敛已补；核密度加 `N^{−w}`。
- **R3**：`F_h∈C_c^∞([0,∞))`；`F̃_h` 只在 `Re w>0` 全纯（`w=0` 有极点），在该半平面竖带上
  快速衰减；`η/P_N` 的增长估计写出；Lemma C 的围道平移成立。
- **R4**：sharpness **已严格证明**（§6）：`N/2<e^Ξ<N` 用下带边集中 `h_ε`，
  `F_h(N)→−c²∫_{N−e^Ξ}^{e^Ξ}x^{1/2}(N−x)^{1/2}dx<0`；`e^Ξ≥2N/3` 用 `v_N` 的 `−c_φ𝔖(N)`；
  并集覆盖 `(N/2,∞)`。
- **R5**：`H²` 延拓已证（HS 核估计 + 两侧连续性 + 光滑剖面稠密），撤回错误的“核有界”说法；
  故 T1/Cor.1 对每个带限 `H²(Γ_N)` 元素成立。
- **R6**：文档笔误/陈旧 bug 注记已修正（tail note 的 `F(2.5)` 真值 `−7.463112`；
  `φ` 的 `I3/Ffun` 脚本本身正确；0.1% agreement 已注明是外推后）。

**当前状态**：v2 声称 N/2 定理对复光滑带限剖面与带限 `H²(Γ_N)` 类均成立，阈值 sharp，
`v_N` 精确复现 `−c_φ𝔖(N)`；唯一外部输入是 tail note 的 eta-尺度恒等式与 Abel 定理。
已交回 referee 做**最终 bounded 复核**（只查 6 项修复与 §5/§6）；若通过，则 K 块数学问题
**已解决**。届时论文应把 Theorem 3.2 重述为 N/2 阈值（非撤回），Corollary 3.3 变为无条件。
### 11.3 最终 referee 复核（Round 176）：v2 是完整证明（仅余文档级修正）

referee 对 v2 的 bounded 二轮复核（`docs/archive/K-block-referee-report.md` 附录）结论：

| 项目 | 结论 | 依据 |
|---|---|---|
| R1 半双线性 `F_h`（Prop. 1(a)–(d)） | **REPAIRED** | 三项 Beta 积分经 Euler 积分分别给出 `I_1^h`、`conj I_1^h`、`−I_3^h`，故 `F_h` 正是单尺度 q-form；实值、`C^∞([0,∞))`、支撑 `[0,2e^Ξ]`、`F_h(2e^Ξ)=0`、`F_h(0)>0`、`∫F_h=0`、相位不变；v1 的双线性式旋转 `e^{−2iφ}`（脚本 [D] 验证到 9 位）。 |
| R2 Lemma A(iii)/控制收敛/`N^{−w}` | **REPAIRED** | 一致 Abel 界 `|S^ε(L)|≤B(L)≤C₁log(eL)`（内层交错和 ∈[0,1]）⇒ `|inner_j^ε|≤C₁log(eL_j)(sup|F_h|+TV)`；`Σ_j ρ^j2^{−(j+1)}log(eL_j)<∞`（含 ρ=1）；ε→0、ρ→1、`N^{−w}` 均通过。仅有一处显示式写错（`Σb_m⌊L/m⌋=B(L)` 应为 `|S^ε(L)|≤Σ_{m≤L}b_m=B(L)`，纯文档）。 |
| R3 `F̃_h` 极点/衰减/增长；Lemma C | **REPAIRED** | `F̃_h` 在 `Re w>0` 全纯（`w=0` 极点）；IBP 两个边界项在 `Re w>0` 与 `A=2e^Ξ` 平坦处均消失 ⇒ 竖带上快速衰减；`|η(u+iT)|≤C(1+|T|)^{1/2}`、`P_N` 有界；`1−ρ2^{w−1}` 零点在带外；留数 `F̃_h(1)=0`；`c₁>1` 逐项反演绝对收敛。 |
| R4 Theorem 2 sharpness | **REPAIRED** | case (i)：`L_ε→cx`、`|L_ε|≤Cx`、`I_1(N)=0`、控制收敛 ⇒ `F_h(N)→−c²∫√(x(N−x))dx<0`，`k≥2` 项为零；case (ii)：`v_N` 在 `e^Ξ≥2N/3` 给 `−c_φ𝔖(N)`；`2N/3<N` ⇒ 覆盖全部 `e^Ξ>N/2`。脚本 [E] 数值收敛到 asymptotic `−0.1602901`。 |
| R5 `H²`/`L²` 延拓 | **REPAIRED** | Lemma E 的 HS 估计指数核验（`p=2σ+2≥2`、`q=2σ′+2≥2`、卷积 `≲(1+|u|)^{−min(p,q)}`、剩余积分收敛因 `min−1/4≥7/4>1`）⇒ K 核是 `L²(Γ_N)` 上的 HS 核；Lemma F 连续性 + 光滑剖面稠密 ⇒ 对每个带限 `H²`（乃至 `L²([−Ξ,Ξ])`）元素成立；`N≥e⁸` 覆盖论文 `N>e^{10}`。 |
| Prop. 7.1、数值 [D]–[G] | UNCHANGED / CORRECT / CONSISTENT | `L_x=Φ(x/N)`、`I_1(N)=0`、`I_3(N)=c_φ` 复核；脚本全表与 v2 §8 一致。 |

**总体结论**：v2 是 **T1（精确闭式）、C1（`e^Ξ≤N/2 ⇒ K=0`）、S1（sharpness）的完整证明**，
模 tail note 的初等求和界 `B(L)≤C₁log(eL)`（Theorem 2(a)）与标准分析（Abel 定理、Beta/分步恒等式、
ζ 凸性界）；Lemma A 已在 v2 内重新证明，不再是外部输入。复 `ĥ`、Lemma A 控制收敛、sharpness、`H²` 延拓
四个缺口均已真正修复。

剩余问题仅为**文档级**（floor 等式显示、§8.1 的 1e−7 措辞、Appendix B 中间常数、脚本交叉引用），
已要求 v2 作者修正。

### 11.4 最终状态：K 块数学问题已解决

- **结论**：对每个带限 `h`（含复 `ĥ` 与带限 `H²(Γ_N)`），
  `⟨K_N h,h⟩ = Σ_{k≥1}𝔖(kN)F_h(kN)`；若 `e^Ξ≤N/2` 则 `=0`；阈值 `N/2` 是 sharp 的；
  `N²/2` 版本为假（`v_N` 在 `e^Ξ=2N/3` 反例）。
- 论文修正方向：Theorem 3.2 **重述**为 `e^Ξ≤N/2`（不是撤回），摘要删 “weaker N²/2” 句，
  Remark 3.5 改 sharpness at N/2，Corollary 3.3 变为（在 Thm 3.1 之后的）无条件定理。
- **Lean 侧**：`ContourFinal.hKvan` 的数学内容已解决，但形式化（eta-尺度恒等式 + Mellin 反演 +
  围道平移 + `F_h` 性质）是新的、规模可观的分析工程；在完成前 Lean 仍保持条件版，不能把
  `T_N_quadForm_vanishes_on_band_PDI` 当作无条件的 Lean 定理。

## 十二、Round 177：论文 main.tex 已按 N/2 修订并编译通过

- `docs/paper/main.tex` 已修改：摘要、Theorem 3.2（阈值 N/2 + 新证明 sketch）、Remark 3.5、Corollary 3.3（加证明，成为无条件推论）、新增 Appendix `app:K`（完整证明）。
- 用 `tectonic` 编译成功（`cd docs/paper && tectonic -X compile main.tex --outdir /tmp/texout`；产物 `docs/paper/main.pdf`，无 undefined reference）。
- 全篇 `N^{2}/2` 仅保留在 `thm:quant`（P−D 定量界，与 K 无关）；正文已无旧表述。
- **下游定理检查**：§4 HS 归约、§4 Poisson 局部性、§5 变分上确界、§6 矩阵元恒等式、§7 认证反例、§8 数值判定、§9 结构讨论均不依赖 K 块阈值，无需改动；`thm:quant` 保持原样。
- 仓库其它文档已同步；**Lean 侧仍为条件版**（`hIntK`、`hKvan` 未消去）。
