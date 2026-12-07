# Lean 完成度复核

## 2026-12-07 的核验结果

提交 `aeb3b04` 的全量构建通过 10632 个 jobs。审计覆盖 1614 个声明，产生 1617 份报告，异常公理为 0。以下条目按数学陈述区分已证明的结论和仍需证明的条件。[该次提交](https://github.com/tokg-venv/goldbach-liu-structural/commit/aeb3b046a7d46a4ee9ad91fd980e05ceb901fa24)

| 论文位置 | 可核验的结论及其范围 |
|---|---|
| Appendix K1–K15 | 交接清单逐项给出顺序、论证路线和验收方式。K3 在一般光滑剖面上给出闭半轴 C¹，原点处光滑等价于一个加权矩为零。[逐项清单](APPK-CLOUD-HANDOFF.md) · [K3 判据](../../lean/paper/src/KAppendixOriginProfile.lean) |
| 第 3 节 | `kernelIntegrable_KkernelC_L2` 给出独立 L² 线数据的全部六项可积性。`T_Nc_vanishes_on_closed_fourier_band` 给出修正阈值 e^Ξ≤N/2 下的完整剩余二次型消失。原始 Hardy 算子的单侧支撑还有相应的充要条件。[可积性](../../lean/paper/src/ContourIntegrableKTwo.lean) · [闭频带消失](../../lean/paper/src/ContourClosedBand.lean) · [原算子阈值](../../lean/paper/src/LiLiuOneSided.lean) |
| 第 4 节 | 在两边同时采用有限高度或同时采用完整竖线时，D 核的平方积分各有精确分解。对每个正模数、正竖线实部和有限 T≥0，把有限 Poisson 系数用于全线左端会严格少算正质量。[分解](../../lean/paper/src/DHilbertSchmidt.lean) · [严格不等式](../../lean/paper/src/DHilbertStrictTruncation.lean) |
| 第 5–6 节 | 修正的 Hardy 能量权使用 β−α。对固定支撑和零模型矩约束，光滑窗口矩阵元有精确变分上确界。原矩阵元的移位公式给出两个算术方向和模型积分。[能量](../../lean/paper/src/RieszDirichletEnergy.lean) · [上确界](../../lean/paper/src/GreenWindowDensity.lean) · [矩阵元公式](../../lean/paper/src/RieszWindowMatrix.lean) |
| 第 7 节 | 归档窗口在 N=40022、90014、90026 全部满足 Q>δ，三个模数的原始临界线条件均被反例排除。独立整数程序还给出更窄的 Q 区间；这些小数端点的 Lean 核验单独记录。[三点证书](../../lean/paper/src/CertificateRefutation.lean) · [各分量和精度](../REMAINING.md) |
| Hexagon | 引用原文所给的模数个数下界、素数对和原算子范数下界已组装。附录写出的近 1 相对密度更强；所用单个剩余类在偶数中所占比例趋于零。[原文结论](../../lean/paper/src/HexagonRealBlocks.lean) · [密度界](../../lean/paper/src/HexagonRowDensity.lean) |
| Li–Liu 主定理 | 已核验的 GRH 依赖消去了原 GRH 输入。原 (S) 的存在性等价于一个明确的逐点最大候选 H 沿偶数趋向无穷。H 的发散性仍待证明；有限窗口的谱反例只排除对应模数上的界。[量词和最大候选](../../lean/paper/src/LiLiuLargestProfile.lean) · [主定理及素数对推论](../../lean/paper/src/LiLiuMain.lean) |

## 2026-12-06 的历史复核

目的：给云端代理一份“哪些已经形式化、哪些没有”的权威清单，避免重复劳动。
复核基准：commit ce4d030（Round 205）；文档修正提交 781448d 之后。
方法：逐项检查 lean/paper/src 中的定理名、模块、构建与 audit_all.log；
未重写证明，也未对每条定理的论文忠实性做逐字复核（这是另一项工作）。

**Round 207 之后的进展。** 对开 Beta 区域的竖线，`continuous_KkernelC_onLines` 已证明核在两个竖线参数上联合连续；`kernelIntegrable_KkernelC` 已证明带限轮廓数据所需的全部六项可积性。对两条独立的带限 $L^2$ 输入，K 块在 $e^\Xi\le N/2$ 时消失；在 $e^\Xi<N/2$ 时，推论 3.3 的完整剩余二次型消失。两个结论均适用于 $0<\alpha,\beta<1/2$ 且 $\alpha\ne\beta$。下文保留 Round 205–207 的历史状态。核对当前结果请见 [K 块可积性](../../lean/paper/src/ContourIntegrableK.lean)、[带限消失定理](../../lean/paper/src/ContourFourierCollapse.lean) 和 [逐项进度表](../PROGRESS.md)。

## 0. Round 205 的规模

- 源文件：216 个 .lean
- 行数：30,458 行
- theorem/lemma 声明：999 条
- audit_all.py：AUDIT PASSED，1002 reports / 999 declarations，0 unexpected axioms
- lake build：10058 jobs，成功
- Lean v4.35.0；Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679

重要：docs/FORMALIZATION.md 和 docs/SUMMARY.md 顶部的“83 个文件 / 6477 行 / 272 条”
是更早的快照。最近一次逐项核验见本页开头。

## 1. 已在 Lean 中完整形式化（作为定理存在，构建与审计通过）

说明：这里的“完整”指该 Lean 定理已经存在且不依赖 sorry/自定义 axiom；
定理可能带有论文本身的模型假设（例如 PhiSix/C^6/C^7、N>0、支撑/边距等），
这些是论文类的定义域限制，不是未证的数学缺口。

### 1.1 Li–Liu 黑箱（9 个中已闭合的部分）

| 黑箱 | 状态 | 关键 Lean 定理 | 模块 |
|---|---|---|---|
| Lemma 4.1（K_- 显式公式） | 完整 | KBlock.signed_sum_eq_Kminus, KBlock.Kminus_eq | KBlock.lean, Kminus.lean |
| Lemma 5.2（等距 (5.3)） | 完整 | Hardy.hardy_isometry | Hardy.lean |
| Prop 3.2（正性/核/秩界/计数） | 完整 | PNGram6.PN_gram, PNGram8.PN_quadratic_form_nonneg, PNCount.two_mul_card_odd_eq_totient | PNGram*.lean, PNCount.lean |
| Prop 4.4（(2.12) 恒等式） | 完整 | KModelContinuation.KNc_eq_212, KModelContinuation.KminusG_Gamma_factorization, KModelContinuation.SN_eq_SNc | KModelContinuation.lean |
| Prop 4.5（E_N 组装） | 完整（以 (2.12) 右端为定义） | ENConcrete 定义 + EN_differentiableAt_KN212 | ENConcrete.lean |
| Lemma 3.4（(3.6)/(3.8)/(3.9)） | 完整，余两个论文引用假设 | Lemma34Zchi.Zchi_eq_logDeriv, Lemma34Identity.gchi_eq_lemma34, Lemma34ZeroGrowth.gchi_growth | Lemma34*.lean（21 模块） |
| Lemma 4.3（S_N Euler 乘积 + (4.6)） | 完整 | H0Seven12SN.SN_eq_eulerProduct, H0Seven12Zeta.norm_SN_mul_Htilde0_strip_le | H0Seven12SN.lean, H0Seven12Zeta.lean |
| Lemma 7.2（(7.4)–(7.12) 全部） | 完整 | H0Seven12Full.seven12_double_contour_eq, H0Seven12Diag.seven5_double_contour_eq | H0Seven12*.lean, MellinPow*.lean, MellinBundle.lean |
| Lemma 7.1 的衰减部分 | 部分完成 | MellinDecaySix.norm_mellin_decay_six, H0DecayNine/… 的 (7.9) | MellinDecaySix.lean, H0DecayNine.lean 等 |
| Prop 7.4（Riesz 向量/精确范数） | **未完成** | — | — |

Lemma 3.4 的两个剩余输入是论文引用的标准结果，已在 docs/LEMMA34-STATUS.md §三 记录：
Lemma33Data（Mittag-Leffler/Stirling）与 heuler（Euler 因子关系）。
它们不是本项目新引入的猜想，但也不是 Lean 定理；云端若要“无条件化 Lemma 3.4”需先补这两项。

### 1.2 本笔记的算术/结构性结果

| 结果 | 状态 | 关键 Lean 定理 | 模块 |
|---|---|---|---|
| Prop 3.5 的 e^s 项 | 完整 | CountCoprime.linear_count_asymptotic | CountCoprime.lean |
| Prop 3.5 的 e^{2s} 精确和 | 完整，312 组暴力比对 | CountCoprime.card_pairsUpTo_eq | CountCoprime.lean |
| Prop 3.5 的 e^{2s} 渐近（显式误差） | 完整 | CountCoprime.count_asymptotic_error | CountCoprime.lean |
| Thm 7.1 的区间算术步骤 | 完整（条件于数值区间） | Certified.certified_90014/90026/40022, DeltaN.certified_*_deltaN | Certified.lean, DeltaN.lean |
| Thm 5.1 的 Courant–Fischer 代数步 | 完整（抽象变分公式） | Variational.variational_formula, norm_eq_iSup_rayleigh | Variational.lean |
| GRH 作为定理引入 | 完整 | GRHAvailable 五条定理 | GRHAvailable.lean + grh-compact |

注意：Thm 7.1 的 Lean 定理带有显式数值输入（normT 下界/Q 的严格包络/区间），
不是“无条件证明了 (R) 失败”；严格数值包络仍未在 Lean 中完成。

### 1.3 Appendix app:K 已完成的 Lean 部分

- 接口/S0.5：KkernelC、KquadFormBlockC、KAppendixDataC、KClosedFormIdentityC、
  KquadFormBlockC_eq_zero_of_appendix、KquadFormBlockC_zero_on_band_of_appendix、
  KquadFormBlockC_eq_zero_of_closedForm、KAppendixDataC.ofFh。
  这些把“闭式 + 支撑 ⇒ K 块消失”的桥接完成了，但闭式本身仍是假设。
- 定义：AppendixProfile、Lplus、Lminus、I1、I3、Fh。
- S1 初等性质：L±/I1/I3/Fh 的支撑消失、I3 实值、相位不变、共轭不变、零剖面、
  Lplus/Lminus/I1/I3/Fh 的 smul/conj 结构。
- Beta：beta_identity_third、beta_first_mobius、beta_identity_first_improper、
  beta_identity_second_improper、beta_ofReal_cpow_eq_exp、intervalIntegrable_beta_kernel。
  三个 Beta 恒等式 (4.2) 已全部形式化。
- S2 系数层：etaCoeff、PNcoeff、cCoeff、PNcoeffR、BsumR、Bsum、BsummatoryPolylog；
  PNcoeff_prime/prime_pow/two/even/mul、cCoeff_two、cCoeff_prime、cCoeff_prime_pow_two/odd、
  etaCoeff_odd/even、BsumR 的基本性质。

**未完成**：I1/I3 收敛性、Fh 的 C^∞、Fh(0)>0、∫Fh=0、eta-尺度恒等式、
Fh 的 Mellin 反演、围道平移、闭式、sharpness、H² 延拓。
App K 的分析核心仍全部未形式化；S1 只完成了定义/支撑/对称性/Beta 工具。

## 2. 部分完成 / 条件性完成（不要把“有定理”误读为“论文定理已证”）

### 2.1 Theorem 3.1（P−D 坍缩）与 Corollary 3.3

已有：
- ContourAssembly.PNQuadFormIdentity_on_band：P 块 = 算术二次型；
- ContourAssembly.PN_collapse_on_band：带限类上的 Thm 3.1（P 块坍缩）；
- ContourAssembly.hD_on_band：D 块对角和；
- ContourIntegrableP.kernelIntegrable_Pkernel_forall、
  ContourIntegrableD.kernelIntegrable_DkernelC_forall：P/D 块可积性已作为定理；
- ContourDMirror.hD_of_band / ContourAssembly.hD_on_band：D 块恒等式已是定理。

**2026-12-06 Round 206 更新**：P/D 装配已经完成。
新增 `ContourFinal.T_N_quadForm_vanishes_on_band_PDI`：它只要求 `hIntK` 与 `hKvan`，
内部用 `kernelIntegrable_Pkernel_forall`、`kernelIntegrable_DkernelC_forall`、
`TquadFormKernel_Pkernel_eq_PquadForm_of_band` 把 P/D 可积性与 P 块 Fubini 识别替换为定理。
旧版 `T_N_quadForm_vanishes_on_band`（五个假设）保留以兼容旧调用。
因此 Cor 3.3 的 Lean 状态现在是：**只差 K 块可积性 hIntK 与 K 块消失 hKvan**。

**Round 207 进展（hIntK 未关闭）**：新增 `ContourIntegrableK.lean` 的
`norm_KkernelC_uniform`：在 `0<α,β<1/2` 下给出与 t,u 无关的 HS 型界
`‖KkernelC N (onLine α t) (onLine β u)‖ ≤ C`。
但把该界提升为 `KernelIntegrable` 还需要 `KkernelC` 沿竖线的可测性；
Mathlib 当前没有 `Complex.Gamma` / `riemannZeta` 的全局 `Measurable` 引理，
直接 `measurability` 失败。下一步需要先证这些可测性，或改用 `Kminus`（Beta 积分）
在 Beta 区域内替代 `KminusG`。**不要把 hIntK 记为已完成。**

### 2.2 Theorem 3.2（K 块消失）

- 数学证明：已完成并两轮 referee 核验（N/2 阈值；见 docs/archive/K-block-N2-attack-v2.md、
  docs/archive/K-block-referee-report.md）；
- Lean：只有接口与 hKvan 假设；App K 的分析证明未形式化；
- 旧 N²/2 版本为假（v_N 反例）。

### 2.3 Theorem 3.3（P−D 定量坍缩）

- Quant.lean 定义了 B_m、配对计数、部分求和界；
- 但完整的 thm:quant 没有形式化；只有组件。

### 2.4 第 4 节 HS 精确归约 / Poisson 局部性

- Poisson.lean 只证明了 A_sigma(0) 的积分值（L=0）；
- Hilbert–Schmidt 归约、Poisson 局部性的完整定理未形式化。

### 2.5 第 5 节变分上确界

- Variational.lean 有 Courant–Fischer/二次型补全等抽象步骤；
- 第 5 节完整的变分上确界定理未形式化。

### 2.6 第 6 节矩阵元恒等式

- Identity.lean 只有算术侧的 lambdaSum 定义；
- Hexagon.MatrixElementIdentity 只是陈述模板，不是定理；
- 完整的 thm:identity 未形式化。

### 2.7 第 7 节认证反例

- Certified.lean 把“两个严格区间 ⇒ (R) 失败”的算术步骤形式化；
- DeltaN.lean 把 delta_N 的定义与三个上界形式化；
- 但 Q 的严格区间包络、||T_N|| 的严格下界、以及数值生成过程仍未形式化；
  三个 certified_* 定理仍以 normT/delta 的区间为显式输入。

## 3. 完全未形式化（只有数学证明/数值/文档）

- Li–Liu 的条件性主定理（整个 §1–§7 的最终 implication）；
- Lemma 7.1 的 GRH 围道恒等式 (7.2)/(7.3)（注意：这是 Lemma 7.1 的方程，不是 Lemma 7.2）；
- Prop 7.4（条带 Hardy 空间、Riesz 向量、精确平方范数）；
- Appendix app:K 的 S2–S7（eta-尺度恒等式、Mellin 反演、围道平移、闭式、sharpness、H² 延拓）；
- Hexagon 定理 6.1 的算子侧；
- 无条件化（数学上会直接推出 Goldbach，不属于形式化任务）；
- 第 8 节数值判定（计算，不是 Lean 定理）。

## 4. 明确“不要重做”的清单

云端代理若看到下面这些，直接复用，不要重证：

1. Lemma 7.2 全链：H0Seven12Full.seven12_double_contour_eq、
   H0Seven12Diag.seven5_double_contour_eq，以及 H0Seven12Inv/SN/Zeta/Shift。
2. Lemma 7.1 的 (7.1)/(7.9) 衰减：MellinDecaySix.norm_mellin_decay_six、
   H0DecayNine、H0Seven12 的六阶衰减。
3. Lemma 4.1/5.2/Prop 3.2/Prop 4.4/Prop 4.5/Lemma 3.4/Lemma 4.3（见 §1.1）。
4. 三个 Beta 恒等式与 Möbius 换元（BetaIdentity.lean）。
5. App K 的 S0.5 接口、Fh/L±/I1/I3 定义、支撑/共轭/相位/零剖面、S2 系数层。
6. GRH 五条定理（GRHAvailable.lean + grh-compact），不要重新假设 GRH。

## 5. 文档与代码不一致处（需要云端注意）

1. docs/FORMALIZATION.md 的规模数字和“Lemma 7.2 (7.9)(7.12) 未形式化”说法已过时；
   以本文档 §0/§1 为准。
2. docs/SUMMARY.md 顶部的“83 文件/6477 行/272 定理/9130 jobs”是旧数字；
   九黑箱表已更新到 2026-12-06，但顶部统计未改。
3. docs/PROGRESS.md Round 164 说最终装配“只剩 hIntK/hKvan”，
   但 ContourFinal.lean 实际仍有 hIntP/hIntD/hPident/hIntK/hKvan 五个假设；
   P/D 可积性与 P 识别的定理已经存在，但尚未接进 ContourFinal。
4. docs/FORMALIZATION.md 说 Lemma 7.2 (7.9)(7.12) 未做，与 H0Seven12Full/H0DecayNine 矛盾；
   旧文档应视为历史记录。

## 6. 云端下一步（建议）

- 不要重做 §1/§4 中的任何条目；
- App K 的下一个真实缺口是 S1 的 K1/K2（L± 界与 I1/I3 可积性），不是 Lemma 7；
- P/D 装配已完成（Round 206）：`T_N_quadForm_vanishes_on_band_PDI` 只剩 hIntK/hKvan；
  下一步是补 hIntK（K 块可积性）与 Theorem 3.2 的 hKvan。
- Theorem 3.2 的 K 块分析证明仍是最大的未形式化块，不能靠装配绕过。
