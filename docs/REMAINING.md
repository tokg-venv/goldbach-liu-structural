# 剩余工作路线图

> 这份文件回答一个问题：**还剩什么，每一项缺的是什么数学**。不写"需要更多努力"，
> 而是写清每项的精确前置。
>
> **2026-11-30 更新**：Lemma 7.1 的衰减估计 (7.1) 与 Euler 乘积 `P_N` 在 `Re w > 0` 上的收敛、
> 全纯性已并入仓库；此前"Lemma 4.3 完全没做"和"(7.9) 依赖 (3.9)"两处说法已更正。
> Lean 侧的详细交接（设计、坑、估算依据）见 `lean/HANDOFF.md`；下表中的轮数是估计，
> 只有标"已证"的条目有构建与审计作为依据。

> **2026-12-02 更新（非 Lemma 3.4 项，已全部完成）**：新增七个模块并全部并入构建。
> `LogDerivEuler.lean` 证完 `LogDerivEulerExpansion`（命题 `g_chi = -Σ Λ(n)χ(n)n^{-s}`，$\mathrm{Re}\,s>1$，含绝对可和性）；
> `DeltaN.lean` 定义 $\delta_N$ 并证出三个上界与对应的 `certified_*_deltaN`（证书只剩 $\|T_N\|$ 下界）；
> `EulerFactor43.lean` + `Lemma43Residue.lean` 使 **(4.5) 完整闭合**（主恒等式与留数形式）；
> `Lemma43Bounds.lean` 证 **(4.7) 的上下界，且不需要 Mertens**；
> `BandVanishing.lean` + `BandVanishingWeighted.lean` 使 **带权 $H(n)=0$ 完整推导**（Laplace 展开 + Fubini）。
>
> **(4.7) 的实质修正**：论文的上界走 Mertens 乘积定理；这条路线既不必要也不锐。用已证的局部恒等式
> $(1-(p-1)^{-2})(1+1/(p(p-2)))=1$，记 $a_p=1-(p-1)^{-2}$、$b_p=a_p^{-1}$，则
> $$\mathfrak S(N)=2C_2\prod_{p\mid N,\,p>2}\frac{p-1}{p-2}
>  =2C_2\Big(\prod_{p\mid N,\,p>2}\frac{p}{p-1}\Big)\Big(\prod_{p\mid N,\,p>2}a_p\Big)^{-1},$$
> 而 $C_2=\prod_{p>2}a_p\le\prod_{p\mid N,\,p>2}a_p$（补集上的因子都 $\le1$）。于是
> $$\mathfrak S(N)\le 2\prod_{p\mid N,\,p>2}\frac{p}{p-1}\le\frac{2N}{\varphi(N)},\qquad
>  \mathfrak S(N)\le\frac{N}{\varphi(N)}\quad(2\mid N),$$
> 并有下界 $C_2N/\varphi(N)\le\mathfrak S(N)$。也就是说 $\mathfrak S(N)\asymp N/\varphi(N)$，
> 论文里的 $\log\log N$ 是其证明路线（Mertens）的产物，不是真实量级。

> **2026-12-02 更新**：Lemma 7.2 的 (7.5)（对角积分 D(N)）也已完成，与 (7.12)/(7.6) 一起使 Lemma 7.2 完整闭环。终装定理 H0Seven12Diag.seven5_double_contour_eq：doubleContourDN N Φ σ = Ddiag N Φ（Ddiag N Φ = Σ_(n,N)=1 Λ(n)²/n·Φ(n/N)²，即论文 D(N)=N^{-1}Σ Λ²φ(n/N)²），假设 N>0、ContDiff ℝ 7 Φ、边距 r∈(0,1/6)、0<σ≤1/9。

> **2026-12-01 更新**：Li–Liu Lemma 7.2 的 **(7.12)/(7.6)** `I_N(Φ) = −c_φ·𝔖(N)` 已完成（Rounds 99–104：`H0Seven12Inv/SN/Zeta/Shift/Full.lean`；全量构建 + 公理审计通过，终装定理 `H0Seven12Full.seven12_double_contour_eq` 仅依赖标准公理）。Lemma 4.3 的Euler 乘积恒等式 `SN_eq_eulerProduct`、`(4.6)` 竖带增长界、`w=1` 极点可去、矩形围道平移与 (a) 双重→单围道 Fubini 均已并入仓库。**Lemma 7.2 的 (7.5)（对角积分 `D(N)`）与(4.5)/(4.7) 仍未做**；下文表格已按此更新状态。

## 一、已完成（可核查）

| 项 | 证据 |
|---|---|
| Thm 7.1 区间算术 | `Certified.lean`，三个 $N$，余量 32.54%/13.92%/0.329%（`delta` 仍是自由变量，见 §四） |
| Thm 5.1 Courant–Fischer | `Variational.lean` |
| 命题 3.5（$e^s$ 与 $e^{2s}$）| 论文 + `CountCoprime.lean` + `card_pairsUpTo_eq` + `count_asymptotic_error`，312 组暴力比对 |
| `grh-compact` | 9843 任务零错误；五条主定理公理审计见 `lean/grh-axioms.txt` |
| GRH 引入 | `lean/paper/src/GRHAvailable.lean`；论文新增 "Note on the formalisation" |
| $(S)$ 可攻击陈述 | `Critical.IsS_iff_le_tMax` + `docs/S-HYPOTHESIS.md` |
| Lemma 7.2 的 (7.4)(7.11)(7.10)(7.7) | `Beta5.lean`（(7.7) 第二式也已完成：`beta_77_second`）|
| Lemma 7.2 的 (7.8) | `MellinPow35.lean` + `MellinBundle.lean`：`Htilde0_eq_contourRHS_complete` / `Htilde0_eq_contourRHS_model` |
| **Lemma 7.1 的衰减估计 (7.1)** | `MellinDecaySix.norm_mellin_decay_six`；$k$ 重分部积分 `MellinIterate.mellin_iterate_ibp` |
| **Prop 4.4 右端：$P_N$ 在 $\Re w>0$ 收敛且全纯** | `PNConv`、`PNFactor`、`PNLogDeriv`、`PNProdHol.PNprod_differentiableAt`；`KN212_differentiableAt` 与 `EN_differentiableAt_KN212` 不再带 `1 < Re(s+z)` |
| 9 黑箱中 3 个完整闭合 | Lemma 4.1、Lemma 5.2、Prop 3.2 |
| Lemma 7.2 的 (7.10)、(7.11) 复值形式 | `H0Seven12.lean`：`Htilde0_one_eq_zero`、`H0C_natCast_eq` |
| Lemma 7.2 的 (7.12)/(7.6) | `H0Seven12Full.lean`：`seven12_double_contour_eq`（Rounds 99–104）|
| Lemma 4.3 的 Euler 乘积与 (4.6) | `H0Seven12SN.SN_eq_eulerProduct`、`H0Seven12Zeta.norm_SN_mul_Htilde0_strip_le` |
| 孪生素数常数的收敛性与正性 | `H0Seven12Arith.twinPrimeConstant_pos`；`singularSeries_pos'`、`singularSeries_ge'` |

## 二、Lemma 3.4 的证明

奇特征在右半平面上的 (3.6) 和 (3.8) 由 `canonicalZchi_eq_logDeriv` 和 `gchi_eq_lemma34_canonical` 证明。零点级数绝对收敛，并按解析重数计数。Euler 因子和 Gamma 对数导数的条带估计均有证明。对数增长界 (3.9) 中的常数只依赖于所选紧区间。`lemma34_integer_form` 构造同一个双向单调整数枚举，给出原项目记号下的全部三个式子。其输入只有奇特征及各式的数学定义域。[整数枚举](../lean/paper/src/Lemma34Enumeration.lean) · [验收记录](LEMMA34-STATUS.md)
依赖 Lemma 3.4 的项：(7.2)、(7.3)、Prop 7.4 的算子侧、Thm 3.1/3.2/6.1 的围道平移与算子侧；
其中 Thm 3.1/3.2 的围道平移**部分形式化（截至 Round 158，与 Lemma 3.4 相互独立）**：
P 块围道求值完成、类限制接口已证（`ContourPBlock.PquadForm_eq_quadForm`、
`ContourAssembly.PNQuadFormIdentity_on_band`/`PN_collapse_on_band`）；D 块 `hD` 已是定理
（`ContourDMirror.hD_of_band`/`ContourAssembly.hD_on_band`）；`hadd` 代数部分已证，但条件依赖
三个块的 `KernelIntegrable`（Li–Liu Prop 5.3 型输入）；**K 块（定理 3.2）的数学证明已于 2026-12-06 完成**：正确阈值 `e^Ξ≤N/2`（旧 `N²/2` 为假，`v_N` 反例），证明见 `docs/archive/K-block-N2-attack-v2.md`；论文已按 N/2 修订。后续的 `BandCollapse.T_Nc_vanishes_on_fourier_band` 已在两条独立竖线上消去 `hKvan` 和 `hIntK`。逐条见 [`docs/LEMMA34-STATUS.md`](LEMMA34-STATUS.md) §三.D。

## 三、Lemma 7.2 剩余部分与 Lemma 4.3（不依赖 Lemma 3.4，按此顺序做）

| 步 | 目标 | 精确前置 | 估计轮数 |
|---|---|---|---|
| 1 ✅ | **(7.9)**：$\tilde H_0(\sigma+it)\ll_I(1+\lvert t\rvert)^{-6}$，对任意紧区间 $I\subset(0,\infty)$ 一致 | **不需要 Lemma 3.4**，也不需要 (3.9)（论文的证明只对 $H_0$ 分部积分）。需要在 $x=\log y$ 变量里对 $H_0(e^x)e^{\sigma x}$ 做六次分部积分，以及 $H_0\in C^6$；见 `lean/BLOCKERS.md` 末尾"(7.9): what is actually needed" | 8–12 |
| 2 ✅ | **(7.5)**：$\frac1{(2\pi i)^2}\iint \tilde\Phi(s)\overline{\tilde\Phi(z)}D_N(s+z)\,ds\,dz=D(N)$ | (7.1) 已有；Mathlib 的 `mellinInv_mellin_eq` 与 `MellinInversion1.mellinInversion_of_window`；逐项反演 + 求和交换 | 4–8 |
| 3b ✅ | **Lemma 4.3 的 Euler 乘积恒等式**：$S_N(w)=\mathfrak S(N)\,\zeta(w)\,P_N(w)$，$\Re w>1$ | 定义 $S_N(w)=\sum_k\mathfrak S(kN)k^{-w}$；$\mathfrak S(kN)/\mathfrak S(N)$ 在 $k$ 上乘性；Mathlib 有 `riemannZeta_eulerProduct_tprod`、`DirichletCharacter.LSeries_eulerProduct`、`EulerProduct.*`。（数值已核对：$N=194,30030,90014$。）| 6–10 |
| 3c ✅ | **(4.6)**：$S_N(w)$ 在带内的增长 $\ll_{\sigma_-,\sigma_+}\frac{N}{\varphi(N)}(1+|t|)$ | Mathlib **没有** $\zeta$ 的模长界，也**没有** $\Gamma$ 的 Stirling 型界（`Analysis/SpecialFunctions/Stirling.lean` 是定义实 $\Gamma$ 用的序列，不是界）。需用分部求和/Euler–Maclaurin 自建；(7.12) 只需 $|S_N(w)|\ll(1+|t|)^A$、$A<5$ | 5–10 |
| 3d ✅ | (4.5) 留数 $=\frac{N}{\varphi(N)}=\mathfrak S(N)P_N(1)$（偶数 $N$）；(4.7) 对 $\mathfrak S(N)$ 的界 | **(4.5)(4.7) 均已完成**：`EulerFactor43` + `Lemma43Residue` 证局部恒等式、$S(N)P_N(1)=N/\varphi(N)$、留数形式 $(w-1)S_N(w)\to N/\varphi(N)$（沿 $\Re w>1$）。`Lemma43Bounds` 证 $C_2N/\varphi\le\mathfrak S\le 2N/\varphi$（偶数 $N$ 为 $\le N/\varphi$），**不经 Mertens**；论文原文形式 $\ll(N/\varphi)\log\log N$（当 $\log\log N\ge2$）作为推论。关键坑：$\mathbb R$ 乘法不是群，`tprod` 拆分走不通，改走 log/`tsum` |
| 4 ✅ | **(7.12)**：围道平移到 $\Re w=3/2$，从而得到 (7.6) $I_N(\Phi)=-c_\phi\mathfrak S(N)$ | (7.8) ✓、(7.9)、3b、3c；竖线围道平移设施（Mathlib 有矩形 Cauchy 定理 `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`，要自己接到竖线积分与水平边极限上）；$w=1$ 处极点可去（`riemannZeta_residue_one` + (7.10) 的 $\tilde H_0(1)=0$）；$\tilde H_0$ 的全纯性（Mathlib `mellin_differentiableAt_of_isBigO_rpow`）；$\Re w=3/2$ 处逐项 Mellin 反演 | 14–26 |

**(2.12) 恒等式本身**（$K_N$ 等于 (2.12) 右端）：**已形式化**（Round 163，`KModelContinuation.KNc_eq_212`）。
Mathlib 有 `riemannZeta_one_sub`、`Complex.Gamma_mul_Gamma_one_sub`（反射）与 `Complex.Gamma_mul_Gamma_add_half`（倍乘，之前文档误记为缺失）；
注意 Lean 的 `Beta`/`tsum` 在非收敛区是 junk 值，故恒等式需排除 `s,z=1/2` 等点，且围道平移必须用 `KNc`/`KNc212` 而非 `Kminus`。

## 四、笔记 B 层：现状与缺口

| 定理 | Lean 里已有的 | 缺口 |
|---|---|---|
| Thm 3.1（$P_N$、$D_N$ 坍缩）| `PD_diagonal_tsum_on_closed_fourier_band` 在端点也得到无穷对角和 | 正竖线，$e^Ξ≤N/2$。 |
| Thm 3.2（$K_N$ 消失）| `KquadFormBlockC_vanishes_on_closed_fourier_band` 对独立 L² 输入成立 | 开 Beta 竖线可重合，$e^Ξ≤N/2$。 |
| Cor 3.3（$T_N$ 坍缩）| `residual_compression_zero_iff_half` 给出实际剩余算子带内压缩为零的精确阈值 | $N≥2$，两条开 Beta 竖线可重合，充要条件为 $e^Ξ≤N/2$。 |
| Thm 6.1（矩阵元恒等式）| `BandCollapse.riesz_matrix_eq_lambdaSum_sub_modelSum` 证明实际轮廓积分等于正负两类移位算术和减模型和 | 原文的支撑条件给出可能贡献的开区间。区间内某项是否非零还取决于窗口值和 von Mangoldt 权重。 |
| Thm 7.1（$(R)$ 的认证反例）| `CertificateThresholds.lean` 已证三个具体 $\delta_N$ 的双边包络。实际双线算子及能量窗口下界已证。三个点的脚本已复算。 | 已将光滑窗口和两种插值窗口的下界接到 Hardy 边界压缩。三个具体窗口均已通过 Lean 的可容许性检查。数值内核证书的进展及严格下界见下文。 |

这两块不依赖 Lemma 3.4，现已都完成：`LogDerivEulerExpansion`（`LogDerivEuler.lean`）与带限消失（`BandVanishing.lean` 无权重、`BandVanishingWeighted.lean` 带权）。

## 五、$(R)$ 的 $\delta_N$ 包络（**已完成**）

三个阈值使用仓库定义 $\delta_N=\sqrt{\mathfrak S(N)/N}(\log N)^{3/2}$。下表中的三个定理都没有数值假设。

| $N$ | Lean 核验的闭区间 | `CertificateThresholds.lean` |
|---:|---|---|
| 90014 | [0.147566609083, 0.147566682868] | `deltaN_90014_enclosure` |
| 90026 | [0.147559360001, 0.147559433781] | `deltaN_90026_enclosure` |
| 40022 | [0.198146863703, 0.198146962778] | `deltaN_40022_enclosure` |

`CertificateLog.lean` 用二进制缩放和带余项的对数级数包住每个 $\log N$，区间宽度均为 $10^{-12}$。`CertificateTwinPrime.lean` 将 $C_2$ 乘上 $\zeta(2)=\pi^2/6$。若修正后的有限乘积截到 $P\ge2$，遗漏部分的乘积介于 $1-P^{-2}$ 与 1 之间。下界来自相邻整数因子的消去。在 $P=2047$ 上，Lean 用整数乘法核验有限乘积，得 $0.66016167\le C_2\le0.66016184$。三个模数都是二倍奇素数，代入奇异级数后比较平方即得表中区间。

三个具体窗口的 $Q$ 已由独立整数区间程序复核。$N=90014,90026$ 的 Lean 证书还分别给出 $Q>0.18158,0.15354$。[90014 证书](../lean/paper/src/CertificateVerdict90014.lean)与[90026 证书](../lean/paper/src/CertificateVerdict90026.lean)。`CertificateWindowMesh.lean` 把实际插值窗口的范数化成逐单元积分，`CertificateCellMoments.lean` 给出单元能量的双边界，以及 $\sqrt u$ 乘两个一次多项式的精确积分。

## 六、仍然关闭的路线

- **无条件化** —— 等价于在 GRH 下证明哥德巴赫，见 `docs/S-HYPOTHESIS.md` 第五节。
- **Lemma 3.4 之前的 (7.2)/(7.3)、Prop 7.4**。
  这里的 (7.2)/(7.3) 是 Li–Liu **Lemma 7.1** 中的两个 GRH 围道恒等式（不是 Lemma 7.2）；
  Lemma 7.2 的 (7.5)/(7.6) 已完成。Prop 7.4 不是数值项：App K 的 sharpness 情形 (ii)
  的指定频域剖面已在 `KAppendixRiesz.lean` 中直接构造；指定窗口的双线范数见 `riesz_contour_norm_eq_energy`，与论文 Hardy 空间中的对偶性质仍需核对。
## K14 阈值严格性与指定向量

在两条不同的开 Beta 竖线上，`exists_nonzero_KquadFormBlockC_above_half` 对每个 `N ≥ 2` 和 `exp Ξ > N/2` 给出光滑带限非零见证。构造把非负光滑密度放入较窄频带，使中点卷积严格为正，只有第一项奇异级数有贡献。

对 `N ≥ 3`、`exp Ξ ≥ 2N/3` 和支撑于 (1/3,2/3) 的光滑实对称窗口，`KAppendixRiesz.lean` 构造论文指定的频域剖面，验证其 Hardy 权重公式，并证明 L⁺(x)=Φ(x/N)、I₁(N)=0、I₃(N)=cφ、F(N)=−cφ。整个带符号 K 二次型为 +𝔖(N)cφ。指定窗口的双线范数见 `riesz_contour_norm_eq_energy`。


## K15 带限 H² 延拓

`KAppendixHardyExtension.lean` 的 `KquadFormBlockC_closed_form_L2` 和 `KquadFormBlockC_vanishes_at_half_L2` 直接计算原定义的迭代积分。输入是任意平方可积的复角频率剖面，带外几乎处处为零，两条竖线取同一剖面的迹。消失阈值包含等号。

- `memLp_KkernelC_two` 在整张竖线乘积上证明核平方可积。Euler–Maclaurin 余项是指数加权分数部分的傅里叶变换，Plancherel 给出所需的 zeta 均方界。`norm_KquadFormBlockC_le_L2` 给出仓库二次型对任意两条 L² 线数据的范数估计。
- `continuous_Fh_L2` 与 `continuous_K_closed_series_L2` 控制闭式右侧。`mem_closure_smoothProfiles` 通过对正交补测试，证明截于同一频带的光滑剖面稠密。
- `bandLineL2_ae` 对齐两条轮廓迹的傅里叶变换归一化，`exists_continuous_KquadFormBlockC_L2` 证明轮廓二次型只依赖 L² 等价类。

## P 块的角色范围

P 核对奇角色求和。每个奇角色都非主，`differentiableOn_gchi_of_ne_one` 所用的无零点结论来自固定版本的 `grh-compact`。在旧装配要求的右半平面内，主角色的 `L′/L` 在原变量 1 处有留数 −1，对应平移变量 1/2。`not_differentiableOn_gchi_principal` 对每个正模数都排除了旧的全称全纯性前提。K 块的六项可积性与带限消失定理均独立于该前提。P/D 装配只对实际参与求和的奇角色应用全纯性与增长界。

`PLFunctionBounds.lean` 从有界角色部分和与 Abel 求和推出非主角色 L 函数在正半平面的线性增长。`exists_gchi_log_bound_strip` 对每个固定模数和闭正竖带给出非主角色的一致界 `C log(2+|t|)`。证明使用 GRH 的无零点区域、扭曲 Möbius 级数、Borel–Carathéodory 定理和 Cauchy 导数估计。`PquadForm_conj_eq_quadForm_of_densities` 对两条线各自的光滑带限复密度给出奇角色积分的有限算术二次型。该定理直接处理共轭迹，适用于复值测试函数。

`Pkernel_quadraticForm_L2` 证明 P 核的六项可积性，并在任意两条正竖线的 L² 数据上将其二次型识别为奇角色有限和。在 `PDContourAssembly.lean` 中，`PD_formulas_of_densities` 计算两条线分别来自光滑带限复密度时的 P、D 二次型。`PD_cancel_of_densities` 对严格阈值 `exp Ξ < N/2` 证明两块抵消。`T_Nc_vanishes_on_appendixBand` 据此在共同光滑剖面上证明整个解析延拓剩余核消失，不需要角色全纯性、增长、K 块可积性或消失的外部假设。


## 第 3 节的定性结论

两个轮廓分量只需是 L² 函数，各自在带外的傅里叶变换几乎处处为零。对 $e^Ξ≤N/2$，P 块等于正对角和，仓库带符号的 D 块为其相反数。K 块及整个剩余二次型都为零。阈值等号时，算术负同余类唯一可能重合的指标是 $m=n=N/2$。该指标或者与 $N$ 有公共因子，或者等于 1 而 von Mangoldt 权重为零。消失结论允许两条开 Beta 竖线重合。[端点与三个轮廓公式](../lean/paper/src/ContourClosedBand.lean)。

对 $N≥2$ 及任意两条开 Beta 竖线，$e^Ξ>N/2$ 时有非零见证，甚至可以令第二分量恒等于零。证明选在 $N/2$ 与下一个整数之间的频带，此时 P、D 两块仍精确抵消。把第二条线上密度的指数权重吸收到第一条线上，保持 K 二次型的值。复极化把二次型在带上的消失等价为带内正交压缩为零。[算术间隙](../lean/paper/src/ContourBandThreshold.lean)、[单线见证和充要条件](../lean/paper/src/ContourSingleLineThreshold.lean)。


第 3 节的定量结论在 `QuantitativeContour.lean`。两条线的范数平方相加后，`HKernelBound_Hcontour` 得到 √(2π) 的单系数常数。`quantitative_collapse_on_fourier_band` 给出论文配对和的 2π 常数，`quantitativeConstant_le_weightedCount` 取 κ² = B₁。第 4 节的 `PoissonLocalisation.lean` 从双边指数的傅里叶变换推出每个实频率下的显式 Poisson 系数和对称截断极限。


## 第 4 节积分区间与第 5 节权重

`DHilbertSchmidt.lean` 中的 `dHS_factor_on_sets` 对两个时间窗口给出绝对可积的逐项分解。窗口同为 [−T,T] 时两个 Poisson 系数取同一频率，见 `dHS_factor_truncated`。若左边在整条竖线上积分，右边也应取整线系数，见 `dHS_factor_complete_lines`。正文 (4.1) 的 Γ 和有限 T 需要选取一致的积分范围。

在第 5 节设 x=Nu。由两条竖线的 Hardy 权重 w(y)=exp(2αy)+exp(2βy)，可得 1/w(−log x)=x^(2α)/(1+x^(−2(β−α)))。`VariationalGreen.lean` 的 `inv_hardyWeight_neg_log` 证明该恒等式，`hardyWeight_lt_printed_energy` 证明 x>1 且 α>0 时以 −2β 为指数会得到严格较大的能量系数。`certify/riesz_f.py` 和 `h2/d/opt_g.py` 使用 β−α。

`RieszDirichletEnergy.lean` 的 `riesz_contour_norm_eq_energy` 直接以两条边界上的 Fourier–Laplace 积分为左端，证明修正指数后的能量恒等式，窗口只需在正尺度有紧支撑且光滑。

`greenEvaluation_inner`、`greenEvaluation_gram` 与 `dirichlet_green_supremum` 证明精确的 Dirichlet Green 核和带一个约束的上确界。`GreenWindowLoad.lean` 用带符号移位的点值和、平移与反射的积分分别表示算术及模型载荷。`physical_green_supremum` 对模型载荷为零的 Dirichlet 单位球证明相应的精确上确界。`WeightedGreenWindow.lean` 的 `residual_matrix_green_load` 进一步将真实算子矩阵元认同为两载荷之差对窗口的作用，并在权测度 $du/W$ 上证明光滑窗口的范数公式。`GreenWindowDensity.lean` 证明固定支撑的光滑窗口在能量空间中稠密，并在加入一个模型矩约束后保留单位球上的上确界。`smooth_residual_matrix_supremum` 由此算出实际轮廓矩阵元模平方的上确界。

## 第 7 节的归一化和证书

`ContourHilbertOperator.lean` 定义两条竖线的 Hilbert 直和上的有界算子。`residualContourOperator_matrix` 证明其矩阵元等于核的迭代积分。`arithmetic_model_le_residual_opNorm` 对光滑窗口给出算术和与模型和之差的绝对值上界，即实际算子范数乘两个窗口的 Dirichlet 范数。`HardyWindowNorm.lean` 直接从 (5.1) 证明光滑测试窗口属于条带 Hardy 空间，并计算内侧竖线能量的上确界。`hardyBoundarySpace` 是具有几乎处处边界极限的 Hardy 函数之边界数据生成的闭线性空间。`hardyResidualOperator` 把双线算子正交压缩到该空间。`EnergyMatrixBound.lean` 的 `hardy_interpolated_window_matrix_bound` 把这一下界延拓到直接插值下方窗口、对上方窗口除以平方根后插值的情形。`CertificateWindowEnergy.lean` 的 `physical_sample_grid_energy` 证明下方窗口采用 $m=Nu$ 插值时的范数积分，并给出坐标代换带来的 $1/N$。

`rig2/lib_rig.py` 的 `arith_interval` 返回含 $1/N$ 的算术项。`n0/certify_n0.py` 随后把算术项与模型项之和除以两个范数。论文第 5 节和第 7 节证明中的商多除一次 $N$。若对脚本给出的商再除以 $N$，三个上端点都会低于相应的 $\delta_N$ 下端点，见 `rescaled_script_endpoints_lt_delta_endpoints`。算子范数的直接下界使用脚本的归一化。三个实际分段线性窗口都已有定理把 $Q$ 接到算子上，具体数值证书见下文。

按 `n0/report.md` 的参数重新生成了 $N=90014,90026,40022$ 三对窗口，并分别运行了 `n0/certify_n0.py`。复算发现，旧主脚本导出算术项时会把两个高精度端点舍入成同一浮点数，独立模型审计在加权积分为负时会交换区间上下端点。现已采用向外舍入和区间乘法，在同一批窗口上重新计算三个点。$N=90014$ 的独立算术值和独立模型区间均落在主脚本对应的区间中。下表给出向外舍入到 12 位小数的复算区间。

| $N$ | 脚本 $Q$ 区间 | 脚本及 Lean 核验的 $\delta_N$ 区间 |
|---:|---|---|
| 90014 | [0.195586911272, 0.195586922057] | [0.147566609083, 0.147566682868] |
| 90026 | [0.168100323249, 0.168100329000] | [0.147559360001, 0.147559433781] |
| 40022 | [0.198799361727, 0.198799375954] | [0.198146863703, 0.198146962778] |


## Hexagon 的单移位恒等式

Hexagon 原文定理 1.1 要求对每个充分大的 $X$，在 $[X,2X]$ 内找出至少 $X\exp(-(\log X)^\varepsilon)$ 个偶数；每个模数须同时具有至少 $(\log N)^D$ 个小素数表示和所述算子下界。仓库论文附录把相对密度写成了 $1-\exp(-(\log X)^\varepsilon)$，强于引用的定理。原文式 (6) 后取 $d=\varepsilon/3$、$z=(\log X)^d$、$H=z^u$、$M=zH$，所以 $H^{3/2}/M=(\log X)^{d(u/2-1)}$。见[原文定理](../falsify/hexagon_layout.txt#L37)和[参数选取](../falsify/hexagon_layout.txt#L175)。

`HexagonMatrix.lean` 在 $N>2$、两条不同的开 Beta 竖线、下窗口支撑于 $(0,1/10]$、上窗口支撑于 $[4/5,6/5]$ 且在 $[9/10,11/10]$ 上等于 1 时，证明实际轮廓矩阵元等于 $-B_N/N$。算术和只保留 $N-m$ 和 $N+m$，求和范围是 $1\le m<N$ 且 $(m,N)=1$。在 $\alpha<\beta$ 时，`hexagon_bias_le_hardy_norm` 再用 Hardy 压缩的算子范数和两个窗口的精确能量控制 $|B_N|$。Hexagon 第二部分还使用粗糙数计数的 Buchstab 渐近式、短区间素数估计及例外素数对应的算术级数估计。


`HexagonEnergy.lean` 中的 `hexagon_bias_norm_estimate` 对 $\alpha=1/\log N<\beta<1/2$、$0<H\le M<N/20$ 给出
$$
|B_N(B)|\le C(g)\, M\sqrt{N/H}\,\|T_N\|.
$$
下窗口 $B$ 支撑在 $[M,2M]$ 中长至多 $H$ 的区间上，满足 $|B|\le1$、$|B'|\le1/H$。常数只依赖固定的上窗口 $g$，由 `hexagonUpperEnergy` 给出。该归一化只给出窗口范数的上界，零窗口也满足这些条件。后续的 `hexagon_normalized_positive_row` 构造了归一化的大偏差下窗口。


`HexagonBuchstab.lean` 从 $1\le u\le2$ 上的 $\omega(u)=1/u$ 出发，逐个单位区间积分构造函数，证明 $u>2$ 时 $u\omega'(u)=\omega(u-1)-\omega(u)$。若所有充分大的 $u$ 都满足 $\omega(u)\le\omega(u+1)$，微分方程使函数在尾部单调递减，于是尾部导数恒为零。将常值尾部逐个单位区间往回延拓会与初值矛盾。`exists_hexagon_buchstab_parameter` 由此对任意实数 $D$ 和 $d>0$ 找到 $u>4$，同时满足 $d(u/2-1)>D+2$ 与 $\omega(u)>\omega(u+1)$，给出 Hexagon 式 (6) 的两个条件。

在实际的 $B_N$ 上，`HexagonCounting.lean` 已证实由平均偏差能保留多少个模数（`hexagon_many_biased_moduli`）。在 $[X,2X]$ 中剔除满足某个 $1\le m\le U$ 的 $N-m$ 为真素数幂的模数，至多损失 $U\lfloor\sqrt{2X}\rfloor\lfloor\log_2(2X)\rfloor$ 个。对剩余模数和 $1<U<N/2$，若非负窗口至多为 1 且在 $U$ 以上为零，`hexagon_prime_pair_bound` 证明较小素数 $p\le U$ 的不同表示数至少为
$$
\frac{B_N}{\log U\,\log N}-\lfloor\sqrt U\rfloor\lfloor\log_2 U\rfloor.
$$
后续的 `hexagon_prime_pairs_and_original_norm` 用行平均、素数幂例外界与上述计数完成了原文定理 1.1。

## 第 7 节三个固定窗口的整数复核

`lean/paper/data/` 保存三对实际窗口的坐标和系数。每组数据用了一个二进制分母。`n0/window_data.py` 将原归档转为该格式，逐项往返比对所有坐标和系数。原归档的 SHA-256 分别为

| $N$ | 原 `.npz` 的 SHA-256 |
|---:|---|
| 40022 | `fa38c05d26c0f1aed30a492875333b7ed0f7fb38d6477dd01374b154511a971b` |
| 90014 | `e8cd1f72b1268fa7948855a8ccd2382c708e87684c2a85625d4c56b43d1b3b40` |
| 90026 | `247b4bdbdabb82794528587f2ad584b86bc298a54c8d9f90cd0e59cd995a3eb4` |

从仓库根目录运行下列命令可用 Python 标准库核验随仓库保存的窗口。输出包含实际数据文件的 SHA-256、两侧能量、带符号模型项和每一步的区间端点。

```sh
python3 n0/check_window_intervals.py lean/paper/data/*.gbw
```

| $N$ | 整数程序的 $Q$ 闭区间 | $Q-\delta_N$ 的下界 |
|---:|---|---:|
| 40022 | [0.198799371216, 0.198799372414] | 0.000652411529 |
| 90014 | [0.195586918699, 0.195586920224] | 0.048020238133 |
| 90026 | [0.168100327183, 0.168100327543] | 0.020540895704 |

程序在 $2^{-96}$ 网格上向外取整。对数使用带余项的正项级数，平方根使用整数平方根。程序在元素公共细分上积分，用权函数的凹性给出仿射上下界，并对模型中平方根的线性插值误差逐单元求界。`n0/window_integer_bounds.json` 保存完整结果。

`SectionSevenTests.lean` 对这三份具体数据分别证明节点严格递增、端点为零、支撑分离及 $Q_N\le\|T_N\|$。`CertificateWeightChords.lean` 和 `CertificateBernsteinMoments.lean` 证明数值程序使用的弦界及三个一次函数乘积、一次函数乘三次幂的积分公式。表内三个 $Q$ 的端点由独立整数程序计算，尚待全部有限求和和积分包络在 Lean 内核中逐项复核。


对三个固定窗口，`packed_lambdaSum_eq_rows` 已将实际算术项写成带有 $1/N$ 的行和。Lean 已逐个核查 $m=3$ 的两种移位、所有素数幂权重和全部零项，并证明该行对算术项的贡献分别落在下表的闭区间内。

| $N$ | 每个方向的移位数 | $m=3$ 的贡献（Lean 已证） |
|---:|---:|---|
| 40022 | 250 | [0.00866439, 0.00866441] |
| 90014 | 60 | [0.00642540, 0.00642541] |
| 90026 | 60 | [0.00544687, 0.00544688] |

`CertificatePrimeWeights.lean` 通过小素因子筛或互素分解核验每个权重，`CertificateShiftRows.lean` 用精确有理插值、有余项的对数级数和整数平方根包住完整的移位和。三个结论为 `SectionSevenTests.lean` 中的 `witness40022_arithmetic_row_three`、`witness90014_arithmetic_row_three` 和 `witness90026_arithmetic_row_three`。对 $N=90014$，`witness90014_first32` 还证明 $1\le m\le32$ 的全部行贡献之和在 [0.02756448, 0.02756449] 内，包含互素筛选和素数幂零权重。完整窗口的算术、能量和模型积分证书按模数记录于下文。


固定窗口的下侧归一化能量已有完整 Lean 上界。对 $N=40022,90014,90026$，依次为 $1.001861,1.001407,1.002491$。三个 `witness*_lower_energy_le` 分别覆盖 4150、9149、9151 个单元。证明使用两张各 7168 点的网格，核验 $x^{p/q}$ 的有理上界后，在每个单元积分仿射函数的平方。`packed_quotient_eq_components` 核对了算术项、模型项和两个归一化能量中的 $2\pi$ 因子。

`CertificateWindowPositivity.lean` 对每组窗口证明了两个能量均严格为正，对任意实数 $\alpha$ 和固定 $\beta=1/8$ 成立。每个窗口的第一个系数为零，第二个系数非零。第一个非退化单元的能量严格为正，其余单元的能量非负。因此三个归一化商的分母都有严格正性证明。

## Li–Liu 原始主定理与剩余谱条件

`LiLiuMain.lean` 使用固定依赖中 Li–Liu 原陈述的权函数、奇异级数、谱条件及素数对计数。依赖固定于 [conditional-goldbach-lean 的 c55db64](https://github.com/subfish-zhou/conditional-goldbach-lean/tree/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization)。Lean、Mathlib、grh-compact 三者沿用本项目的固定版本。

`liLiu_eventual_GRH` 由 grh-compact 的本原 Dirichlet 特征零点定理给出。原定理 1.1 的定量误差和加权渐近式因而只需对所取的宽度证明 `HypothesisS h`。从 `∃ h, HypothesisS h` 还得到 `liLiu_prime_pairs_of_some_S` 的素数对个数下界和 `liLiu_eventual_goldbach_of_some_S` 的充分大偶数二素数表示。取一个满足该谱条件的宽度仍是独立的数学问题。

## 第 7 节的 90014 窗口证书

`CertificateVerdict90014.lean` 证明固定窗口的商严格大于 0.18158，并给出 `residual_norm_gt_delta_90014`。算术和、模型积分、两个归一化能量及阈值都使用有理界在 Lean 内核中核验。该有限反例针对第 7 节在具体模数上的界。关于充分大偶数的渐近谱条件需要独立论证。

三个固定窗口的精确二进制数据保存在 `lean/paper/data/`。在仓库根目录运行 `python3 n0/check_window_intervals.py lean/paper/data/*.gbw` 可以用整数区间算法独立复算这三个商的包络。

## 原谱条件 (R) 的渐近反例与粗糙数计数

`liLiu_cofinal_norm_growth` 对每个非负整数 $d$ 和每个下界 $K$ 给出偶数 $N\ge K$，使原 Li–Liu 算子满足 $N\lVert T_N\rVert^2>(\log N)^d$。因此要求所有充分大偶数的谱条件 (R) 为假。一族指定的对数宽度逐个不满足 (S)；对任意宽度的存在问题，`liLiu_some_S_iff_discrepancy` 给出充分大偶数上单一尺度算术偏差的一致估计与之等价。谱论依赖固定于 [5609068](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/tree/56090686f4dcc16147ea74548d52184b2cfa89cb/WithGRH435)。

`HexagonRoughCount.lean` 核对两套 Buchstab 函数在 $[1,\infty)$ 上一致。对于固定 $u>1$、$c>0$，`hexagon_rough_rescaled_count_limit` 证明上限为 $cz^u$、所有素因子至少为 $z$ 的正整数个数乘 $\log z/z^u$ 趋于 $c\omega(u)$。`hexagon_weighted_rough_limit` 进一步证明，对归一化变量上的任意 $C^1$ 实权函数 $W$，若 $T>0$ 且 $W(T)=0$，加权和乘 $\log z/z^u$ 趋于 $c\omega(u)\int_0^T W(t)\,dt$。整数截点处排除等于 $z$ 的素因子至多再删去 $\lfloor x\rfloor/z$ 项。

对 Hexagon 式 (5) 取完整初等素数乘积 $Q=\prod_{p\le z}p$，`hexagon_weighted_primorial_limit` 在实数尺度 $z\to\infty$ 上把归一化光滑和严格转到与 $Q$ 互素的整数；端点处有符号权重误差至多为 $2C x/z$。对整数截点 $z$，`hexagon_primorial_totient_ratio_limit` 还证明 $Q/(\varphi(Q)\log z)\to e^\gamma$，并给出 Mertens 乘积的显式误差阶。

`hexagon_progression_average` 对真实矩阵元中的偏差 $B_N$ 给出剩余类平均。用固定光滑窗口对 $N$ 加权之后，其主项是 $S_a$ 乘以主特征的 von Mangoldt 加权和再除以 $\varphi(q)$。误差对所有剩余类一致，包括平移后不互素的情形。定理从已核验的 Dirichlet GRH 得到该估计。`hexagon_regularized_logDeriv_bound` 在 $3/4\le\Re s\le2$ 控制消去极点后的 $((s-1)\zeta(s))'/((s-1)\zeta(s))$，上界为 $C(4+|\Im s|)^2$。在 $m$ 的短区间上对平移的光滑权给出一致主项并由此证明某个 $S_a$ 足够大，仍是 Hexagon 组装所需的一步。

Hexagon 的素数短区间输入已得到幂次节省。`hexagon_chebyshev_power_saving` 从固定依赖已核验的 GRH 证明，对所有充分大的实数 $X$ 有 $|\psi(X)-X|\le C X^{63/64}$。其中 $\psi$ 取 Mathlib 对真实 von Mangoldt 函数的求和。选择 $u>63$ 时，$M=z^{u+1}$ 下该误差与 $H=z^u$ 相比有幂次节省；此处没有使用仅对固定误差参数成立的定理来代入随 $z$ 变化的参数。

`hexagon_sieve_row_identity` 对全部偶数行作有限换序。正项分解成奇数 von Mangoldt 和与互素偏移和的乘积，负项由互素的 $t=a+m$ 参数化。`hexagon_translated_odd_prime_test` 给出任意移动区间 $(a,b]$ 内奇数项的加权主项 $(b-a)\int_1^2 v$，误差至多 $C b^{63/64}+D\sqrt b\log b$。常数与平移和区间长度无关。

第 7 节的第二个固定窗口由 `CertificateVerdict90026.lean` 核验。对 $N=90026$，`witness90026_quotient_gt` 给出商的严格下界 0.15354，`residual_norm_gt_delta_90026` 将它传递到实际算子范数。

Hexagon 的行平均已核验。`hexagon_sieve_total_limit` 证明 $H=z^u$、$M=z^{u+1}$、固定 $u>63$ 时，全部偶数行 $S_a$ 的总和乘以 $\log z/(MH)$ 趋于 $\omega(u)-\omega(u+1)$。当此差为正时，`hexagon_large_positive_row` 构造归一化的非负光滑窗口，并对每个充分大的 $z$ 给出一个偶数 $a$，满足 $S_a>cH/\log z$。短区间主项的误差对全部平移一致，已计入偶素数幂和自然数截断的边界。

`hexagon_dyadic_many` 在实际 $[X,2X]$ 偶数剩余类上，从带权偏差和中扣除小于阈值的项及真素数幂例外，给出剩余模数个数的有限下界。`hexagon_primorial_dyadic_density_scale` 控制 $z=(\log X)^d$ 时真实全素数积的任意固定幂，连同对数因子，均小于 $\exp((\log X)^\varepsilon)$（$0<d<\varepsilon$ 且 $X$ 充分大）。

`hexagon_normalized_positive_row` 把正行的光滑测试正规化，证明支撑长至多 $H$、函数绝对值至多 $1$、导数绝对值至多 $1/H$。`hexagon_original_operator_transfer` 对充分大偶数的真实 Li–Liu 算子给出 $H B_N^2\le C M^2 N\|T_N\|^2$；本仓库与原依赖中相反平移和的求和范围及零端点已经逐项核对。

`hexagon_small_progression_error` 在 $q,U,\log(6X)\le X^{1/32}$ 时把真实剩余类误差控制为 $A X^{7/8}$。`hexagon_count_from_positive_average` 用实际主特征的正质量把 $S_a\ge L$ 化成许多满足 $B_N>L/48$ 的模数，并扣除全部大素数幂例外；该有限定理明确给出 $AX^{7/8}$ 相对于正主项的门槛。

## Hexagon 定理 6.1 的原文密度结论

`hexagon_prime_pairs_and_original_norm`（[Lean 声明](../lean/paper/src/HexagonRealBlocks.lean)）给出了 [Hexagon 原文定理 1.1](../falsify/hexagon_layout.txt#L37) 的两个同时结论。给定 $D,\varepsilon>0$，存在 $C>0$，使每个充分大的实数 $X$ 都有一个由 $[X,2X]$ 内偶数组成的有限集 $G$，其基数至少为 $X\exp(- (\log X)^\varepsilon)$。每个 $N\in G$ 都有至少 $(\log N)^D$ 个不同的素数表示 $N=p+q$，其中 $p<q$ 且 $p\le(\log N)^C$。在同一批 $N$ 上，原始 Li–Liu 算子满足 $\sqrt N\,\lVert T_N\rVert>(\log N)^D$。本项目的依赖提供所需的 Dirichlet GRH，声明无需外加谱假设。

[`HexagonTheorem.lean`](../lean/paper/src/HexagonTheorem.lean) 在整数区间上计数，显式剔除真素数幂例外。实数区间的证明取 $\lfloor X\rfloor$，至多剔除一个端点，并用较小的正指数吸收这项损失。论文附录中的 $1-\exp(- (\log X)^\varepsilon)$ 相对密度仍超出引用定理的结论。

对 (S) 的存在性，`liLiu_no_width_iff_cofinal_discrepancy` 给出反方向所需的具体见证。必须固定一个 $\varepsilon>0$，对每个起点找到更大的偶数 $N$ 和一个容许的实测试函数，使规定尺度的偏差严格超过 $\varepsilon\mathfrak S(N)$ 乘以该测试的范数泛函。反之，`liLiu_main_of_discrepancy` 从每个正精度下对所有充分大偶数的一致界导出一个所有权函数共用的宽度和原始加权渐近式。两者均见 [Lean 声明](../lean/paper/src/LiLiuDiscrepancy.lean)。

独立整数区间程序使用的两类多项式积分已有通用的 Lean 证明。`unit_three_affine_moment` 核对三个一次因子之积，`unit_affine_cubic_moment` 核对一次因子与另一个一次因子的三次幂之积。[逐单元积分公式](../lean/paper/src/CertificateBernsteinMoments.lean)

对 $N=40022$ 的归档窗口，`witness40022_lower_energy_le` 核验全部 4150 个下窗口单元，得到能量上界 $1.001861$。`sum40022To3209` 还证明两种方向各 250 个移位在 $1\le m\le3209$ 上的带符号算术贡献位于 $[0.193561160,0.193573220]$。完整算术和取到 $m=4001$。[能量证明](../lean/paper/src/CertificateLowerEnergy40022.lean)与[前 3209 行](../lean/paper/src/CertificateRows40022To3209.lean)。

上窗口能量可按原始二进制系数逐段核验。`check_upper_mass_on_leaves` 证明整型网格求值和局部树读取给出原有的能量界。`extend_upper_energy` 只在前一段的起点与整数上界匹配时接续下一段。$N=40022$ 的上窗口共有 1,004,249 个单元。[Lean 检查器](../lean/paper/src/CertificateChunkEnergy.lean)与[分段装配](../lean/paper/src/CertificateUpperEnergyPrefix.lean)。

第 7 节的证书现在也适用于 Li–Liu 原文定义的四元数谱函数。两个定义的奇异级数和 Beta 区域内的带权积分核逐点相等，Hardy 迹等距映射给出同一模数下的范数比较 `sectionSevenOperatorNorm_le_original`。因此，在 $N=90014,90026$ 各有 $\neg\mathrm{SpectralR}$；在 $N=90014$，宽度 $\eta=1/4$ 的 $\mathrm{SpectralZeroFree}$ 也不成立。每个结论都使用原始算子和实际边界 $\alpha_N<1/8$。[核的一致性](../lean/paper/src/SectionSevenKernelAgreement.lean)、[算子范数比较](../lean/paper/src/SectionSevenOriginalNorm.lean)和[有限模数的谱结论](../lean/paper/src/SectionSevenOriginalCases.lean)。

对 $N=40022$，Lean 已核验两种方向各 250 个移位在全部 $1\le m\le4001$ 上的贡献，并证明实际窗口的归一化算术项位于闭区间 $[0.194303032,0.194317705]$。[完整算术包络](../lean/paper/src/CertificateArithmetic40022.lean)。

独立整数程序的逐单元舍入误差已有 Lean 证明。`shifted_cell_enclosure` 同时处理两个仿射窗口的有符号乘积和平方根的弦插值，得到程序中模型积分的误差系数。`rounded_lower_energy_cell` 和 `bounded_upper_energy_cell` 把两条仿射权函数界转成上下窗口能量积分的闭区间，并保留下窗口取整后的非负下界。[模型积分](../lean/paper/src/CertificateShiftedCellError.lean)与[能量积分](../lean/paper/src/CertificateRoundedEnergy.lean)。

当 $N\ge4$ 且 $8<\log N$ 时，第 7 节实际 Hardy 压缩算子的范数等于 Li–Liu 原算子的范数。`sectionSevenOperatorNorm_eq_original` 用核列在两条边界的真实取值及自伴性，证明压缩保留完整算子范数。`liLiu_some_S_iff_sectionSeven_norm_decay` 随之给出原文宽度存在性的充要条件：对每个 $\varepsilon>0$，所有充分大的偶数 $N$ 都满足正文算子的 $\|T_N\|\le\varepsilon\mathfrak S(N)$。这个一致衰减估计仍待证明。[算子范数等式与宽度判据](../lean/paper/src/SectionSevenNormEquality.lean)。

对精细模型网格，`join_model_slice` 证明独立验算相邻小区间后，带符号整数和与原网格累加器逐项相同。分段只改变每次交给内核的矩形数量。已用两个移位同时核对直接求和与分段求和。[模型网格检查器](../lean/paper/src/CertificateModelSlices.lean)。

对三个实际存档窗口，Lean 已独立核验第一个移位在 $3\le Nu\le13/4$ 上的带符号模型贡献。方法在两套节点的共同细分上精确积分 $\sqrt y$ 乘两个一次函数，只对原函数中的端点平方根作有理包络。三个局部结果的区间长度均为 $10^{-24}$，两个平移方向都包含在内。[共同网格与反射](../lean/paper/src/CertificateCommonMesh.lean)及[三个窗口的第一移位单元](../lean/paper/src/CertificateSignedCells.lean)。

设 $h$ 是 Li–Liu 用来指定零点排除带的函数。存在一个与 $h$ 无关的严格递增偶数序列 $N_i$，使每个满足 (S) 的 $h$ 对每个整数 $d\ge0$ 都有 $(\log N_i)^d h(N_i)/\sqrt{N_i}\to0$。因此，对任意 $c>0$ 和固定 $d$，只要所有充分大的偶数都满足 $h(N)\ge c\sqrt N/(\log N)^d$，该 $h$ 就无法满足 (S)。这仍允许增长更慢的函数，例如 $h(N)=\log N$；它是否满足 (S) 仍待证明。[必要增长条件与反证](../lean/paper/src/LiLiuWidthGrowth.lean)。

对每个沿偶数发散到正无穷的给定上界 $g$，原始谱条件 $(\exists h)\,(S)(h)$ 与下述命题等价：存在全局单调不减且趋于正无穷的 $k$，它在充分大的偶数 $N$ 上满足 $k(N)\le g(N)$，并且满足原始 $(S)$。证明用偶数尾部的下确界，并验证缩小零点排除带后原谱条件仍成立。这个等价命题尚未给出满足 $(S)$ 的实例。[单调宽度的等价条件](../lean/paper/src/LiLiuMonotoneWidth.lean)。

窗口 $N=40022$ 中，前六个移位（$1\le k\le6$）的模型加权和上界是 $-404974665070/2^{48}$。Lean 已核验这六项的 7,168 个积分小区间及其拼接。[六项模型证书](../lean/paper/src/CertificateModel40022To6.lean)。

三个归档窗口的 $k=1$ 移位已分别从真实首节点起按共同细分核验前 32 个小区间。每个部分积分的双侧界宽 $32\times10^{-24}$。通用定理 `check_full_model_partition` 用首末节点覆盖整个下侧支撑，逐段核对两个有向平移的节点区间；检查成功即得到原始整移位的双侧界。[完整网格验证与三个前缀](../lean/paper/src/CertificateModelPartition.lean)。

对 $N=40022$，前 20 个带符号移位的模型加权和上界为 $-763457475179/2^{48}$，累计 14,336 个积分区间已通过内核核验。[前 20 项](../lean/paper/src/CertificateModel40022To20.lean)。

K3 原点的光滑性由实际剖面的加权矩完全决定。每个正带宽都存在一个光滑带限剖面，使所有竖线对的 $F_h$ 在任意右邻域上均非 C²。矩为零时，$F_h$ 在整个闭半轴上光滑。[完整判据和反例](../lean/paper/src/KAppendixOriginProfile.lean)。

对所有合法带限剖面，`Fh_contDiffOn_one_Ici` 证明 $F_h$ 在 $[0,\infty)$ 上是 C¹。平方根项的一阶导数在正半轴由 $1/2$ 一致控制并连续延拓到原点。结合非零加权矩的反例，C¹ 是对所有剖面统一成立的最优整数阶正则性。[无条件 C¹ 定理](../lean/paper/src/KAppendixOriginFirstDerivative.lean)。

在固定依赖自身的 Hardy 空间里，取 $N≥4$、$0<a<1/8$ 及 $Ξ≥0$，Li–Liu 的 `ConditionalGoldbach.residualOperator` 在带限迹子空间上的正交压缩为零，当且仅当 $e^Ξ≤N/2$。证明把光滑见证实现为原始 Fourier–Laplace 空间里的向量，并对齐所有矩阵元。此处只需要固定依赖提供的定理。[原始算子的严格频带阈值](../lean/paper/src/LiLiuBandThreshold.lean)。

原定义中的六项 `KernelIntegrable` 对两条开 Beta 竖线上任意独立的 L² 代表函数均成立。前四项对每一个基点成立。证明用同一个 L² 函数的平移控制每一行，再用 Hilbert–Schmidt 配对得到两个外积分。`residual_blocks_integrable_L2` 同时给出 P、D、K 三块的全部可积性，允许竖线重合，也允许数据带外有质量。[任意 L² 数据上的 hIntK](../lean/paper/src/ContourIntegrableKTwo.lean)。

对于真正的 Li–Liu Hardy 空间，取带宽 Ξ = log(N/2)。令 Q 为该闭带子空间的正交补投影。由带内压缩为零和自伴性得到 ‖TQ‖ ≤ ‖T‖ ≤ 2‖TQ‖。`liLiu_some_S_iff_high_frequency_tests` 因而把 (S) 的存在性等价地归约到正交补内的输入向量，输出在整个 Hardy 空间中取范数。仍需证明该界相对奇异级数在全部充分大偶数上一致趋零。[高频测试条件](../lean/paper/src/LiLiuHighFrequency.lean)

在 $N=40022$ 的第 1–76 个移位上，带因子的模型和上界为 $-917486756706/2^{48}$，累计 21,824 个积分小区间已由内核核验。[前 76 项](../lean/paper/src/CertificateModel40022To76.lean)。

上窗能量检查器支持任意显式起点。各区间按原始节点和逐块整数上界独立核验，所得结论经 `join_energy_sums` 合并。原点前缀仍使用原调用形式。[能量区间检查器](../lean/paper/src/CertificateUpperEnergyPrefix.lean)

在 N=40022 的上窗能量积分中，半开索引区间 [917504, 1004249) 的 86745 个单元给出上界 992663989477/2^48，已逐块通过内核核验。[该区间的证书](../lean/paper/src/CertificateUpperEnergy40022Tail.lean)

对 $N≥4$、$0<a<1/8$，原始 Hardy 算子压缩到角频率 $τ≥-c$ 的子空间后为零，当且仅当 $e^c≤N/2$。原始 $(\exists h)(S)(h)$ 等价于在所有充分大的偶数模数上，只对 $τ≤-\log(N/2)$ 的输入验证 $\|T_Nv\|≤ε\,\mathfrak S(N)\|v\|$。这里 $ε>0$ 任取，输出保留完整 Hardy 范数。该等价式把待证问题缩到单侧频尾，衰减本身仍然开放。[单侧支撑与宽度条件](../lean/paper/src/LiLiuOneSided.lean)

在 N=40022 的上窗能量积分中，半开索引区间 [786432, 917504) 的 131072 个单元给出上界 987775641230/2^48，已逐块通过内核核验。[该区间的证书](../lean/paper/src/CertificateUpperEnergy40022To917504.lean)

Hexagon 筛法选取的单个素数连乘模数剩余类，在 $[X,2X]$ 的偶数中所占比例趋于零，即使每个区间都重新选类也是如此。更一般地，模数 $q≤X$ 时，选取 $o(q)$ 个类也只能覆盖相对密度趋于零的子集。因而这一步构造产生的集合最终严格小于论文附录所写的相对密度 $1-\exp(-(\log X)^ε)$。引用原文给出的计数下界为 $X\exp(-(\log X)^ε)$，仍然成立；全部满足素数对与范数条件的模数可能属于更多剩余类。[单类密度定理](../lean/paper/src/HexagonRowDensity.lean) · [原计数定理](../lean/paper/src/HexagonTheorem.lean)

在 N=40022 的上窗能量积分中，半开索引区间 [655360, 786432) 的 131072 个单元给出上界 1364323407507/2^48，已逐块通过内核核验。[该区间的证书](../lean/paper/src/CertificateUpperEnergy40022To786432.lean)

对每个 N≥4、0<a<1/8，将原算子在频率 −log(N/2) 处分解。算子范数 ≤t（t>0）当且仅当每个负频尾向量 y 满足 ‖P A y‖²+t |Re ⟪A y,y⟫|≤t² ‖y‖²，其中 P 投影到互补半线。该条件分别给出 SpectralR 与每个 0<η<1/2 的 SpectralZeroFree 的等价判据。随 N 的渐近上界仍待证明。[精确范数判据](../lean/paper/src/LiLiuTailThreshold.lean)

在 $N=40022$ 的窗口上，Lean 已逐一核验 27,016 个小区间，并累加 250 个移位的模型积分，得到实际模型项 $M\le-0.00436$。[模型包络](../lean/paper/src/CertificateModel40022.lean)。

在 N=40022 的上窗能量积分中，下标 [131072, 262144) 的 131,072 个单元已通过内核核验，上界为 106509353639602/2⁴⁸。[分段证书](../lean/paper/src/CertificateUpperEnergy40022To262144.lean)

每个 N≥4、0<a<1/8 的原算子 A 均非零。设 δ 为原谱尺度，w=(1−√(max(0,1−δ²/‖A‖²)))/2。存在实部恰为 1−w 的四元数谱零点，且所有零点实部均不超过 1−w。因此对每个实数 η，开条带 SpectralZeroFree(η) 成立当且仅当 η≤w；η=1/2 等价于原临界线条件 SpectralR。[零点及端点证明](../lean/paper/src/LiLiuExactWidth.lean)

第 4 节中，将完整两线 D 核 Hilbert–Schmidt 范数平方的双级数截在 |log n−log m|≤R，保留的是下界。漏掉的总量至多为 π² exp(−(2+σ+τ)R)/((1+σ)(1+τ)) 乘以 (∑ₙ dHSWeight(N,σ+τ,n))²，对任意正竖线实部 σ,τ 成立。这给出了所有舍弃对的误差和。[Poisson 局部化误差](../lean/paper/src/DHilbertLocalisation.lean)

对 $N=40022$，原始整线移位积分 $J(1)$ 的全部 7,732 个共同网格区间已由内核核验，得到 $-224773391962584595229/10^{24}\le J(1)\le-224773391962584587497/10^{24}$。这里包含正向和反射两个分支。[完整单移位证书](../lean/paper/src/CertificateSignedShift40022.lean)。

若在式 (4.1) 的左边按完整竖线积分，右边仍用有限 T 的 Poisson 系数，Lean 证明两边对每个 N>0、σ,τ>0、有限 T≥0 都不相等。取一个超过 N 的素数即可证明 D 核在每个等高度点非零。任意有限方框以外因此有正测度的正质量，截断平方积分严格小于全线积分。[有限高度的严格反例](../lean/paper/src/DHilbertStrictTruncation.lean)

在 N=40022 的上窗能量积分中，下标 [393216, 524288) 的 131,072 个单元已通过内核核验，上界为 14408658891765/2⁴⁸。[分段证书](../lean/paper/src/CertificateUpperEnergy40022To524288.lean)

对每个容许的 N，令 w 为原谱函数的最大无零宽度，并令 H(N)=√(min(1/4,w) N 𝔖(N)/(log N)³)。有限个不满足竖线条件的小模数取 H(N)=1。Lean 证明 H 处处为正，在每个容许模数同时达到原条带和 1/4 的双重限制。对正候选 h，最终 h≤H 正好是原 (S) 在增长条件之外要求的界。因此存在满足 (S) 的宽度，当且仅当这个明确的 H 沿偶数趋向无穷；此时 H 本身满足 (S)。H 的发散性仍待证明。[逐点最大候选及原量词](../lean/paper/src/LiLiuLargestProfile.lean)

对 N=40022 的原始整线移位 J(71)，6151 个共同网格单元给出闭区间 [−436805576059005290,−436805576058999139]/10²⁴，宽度为 6151/10²⁴。这与仅用于聚合模型项的单侧矩形上界有不同的精度。[第 71 个移位的双侧证书](../lean/paper/src/CertificateSignedShift40022At71.lean)

在 N=40022 的上窗能量积分中，下标 [524288, 655360) 的 131,072 个单元已通过内核核验，上界为 5026258088989/2⁴⁸。[分段证书](../lean/paper/src/CertificateUpperEnergy40022To655360.lean)

三个存档窗口的 Lean 证书已全部核验。对于 $N=40022,90014,90026$，分别有见证商严格大于 $0.19829,0.18158,0.15354$。每个窗口都违反该模数的残差不等式。

在 $N=90014$，`not_IsS_at_quarter_90014` 还排除了具体选值 $\eta=1/4$。`not_uniform_residual_bound` 排除了从 $\log N>10$ 开始对所有偶数成立的上述残差界。三个有限窗口本身没有决定最终成立的条件 (S)；原文 (R) 的渐近反例另见 `LiLiuSpectral.lean`。 `original_R_fails_40022` 将第三个窗口也落实到 Li–Liu 原始四元数谱函数的零点判据。[第三个反例](../lean/paper/src/CertificateRefutation.lean)。

第 7 节几何权重表的三个实际模数均已核验 96 位初值、14 次开方、乘积递推以及上取整坐标处的权重修正。对每个索引，只需检查计算出的整数除数为正，即可使用实际权重的双侧界。[几何网格证书](../lean/paper/src/CertificateWeightTableOrbit.lean)

对 N=90014 的实际算术项，全部 9000 行和正反方向各 60 个移位给出经 Lean 核验的闭区间 [189786571515580, 189786571655665]/10¹⁵。每个素数幂和零权重均由内核验证。[完整算术证书](../lean/paper/src/CertificateFineRows90014To9000.lean)

第 7 节位移可从分格原函数精确求出。对相邻单元，两个窗口的乘积在节点连续，内部节点只需其系数跳跃与一个平方根；端点单独保留。[Lean 恒等式](../lean/paper/src/CertificateModelKnotJumps.lean) · 在仓库根目录运行 `python3 n0/check_window_intervals.py --model-method primitive lean/paper/data/*.gbw` 可用此原函数的逐格实现复算三个窗口。省略选项使用原弦线法。

对 N=40022、k=71 的全部 6151 个共同单元，整数原函数检查器给出整线移位区间 [−436805576059002259236,−436805576059002246934]/10²⁷。两端均落在先前有理数版本的区间内，宽度缩小了 500 倍。[整数原函数](../lean/paper/src/CertificateIntegerPrimitive.lean) · [整个位移证书](../lean/paper/src/CertificateIntegerModel40022At71.lean)

对 N=90026 的实际算术项，全部 9002 行和正反方向各 60 个移位给出经 Lean 核验的闭区间 [166842812886321, 166842812970535]/10¹⁵。每个素数幂和零权重均由内核验证。[完整算术证书](../lean/paper/src/CertificateFineRows90026To9002.lean)

在三个实际下窗口的首个物理子单元，Lean 已核验第 11108–11110 个几何节点、向下取整的弦线和向上取整的外推直线。所得上下界覆盖整个实区间，包括非有理内点。[插值证明](../lean/paper/src/CertificateWeightInterpolation.lean) · [三个首单元](../lean/paper/src/CertificateFirstWeightSubcells.lean)

对于式 (4.2) 的实际正位移，第一项绝对收敛当且仅当 Re(s)<1/2 且 Re(s+z)>0；交换 s,z 给出第二项。固定 s,z 时从 h 变到 rh 只需乘 r^(-(s+z))。有限加权移位和只需计算一次 Beta 值。[可积性与缩放恒等式](../lean/paper/src/BetaShiftScaling.lean)

对 N=40022 的实际算术项，全部 4001 行和正反方向各 250 个移位给出经 Lean 核验的闭区间 [194310369566111, 194310369760623]/10¹⁵。每个素数幂和零权重均由内核验证。[完整算术证书](../lean/paper/src/CertificateFineRows40022To4001.lean)

## 最大候选 H 的范数界与区间计数

设原始 Hardy 剩余算子的范数为 $M_N$，奇异级数为 $\mathfrak S(N)$，且 $A_N=N\mathfrak S(N)/(\log N)^3$。每个满足 $N\ge4$ 和 $\alpha(N)<\beta$ 的模数都满足
$$
\tfrac14\min\{A_N,(\mathfrak S(N)/M_N)^2\}\le H(N)^2,
\qquad
\sqrt3\,H(N)M_N\le\mathfrak S(N).
$$
对任意 $D,\varepsilon>0$，每个充分大的 $[X,2X]$ 中至少有 $X\exp(-(\log X)^\varepsilon)$ 个偶数满足 $H(N)<\sqrt N/(\log N)^D$，同一批模数也具有 Hexagon 定理给出的素数表示个数下界。对固定的 $D$，这个关于 $H$ 的上界本身趋于无穷。沿全部偶数证明 $M_N/\mathfrak S(N)\to0$，仍是判定原始 (S) 的关键一步。[范数界与计数](../lean/paper/src/LiLiuProfileDensity.lean) · [范数衰减判据](../lean/paper/src/SectionSevenNormEquality.lean)

## 第 7 节实际窗口的归一化能量

对原始节点文件，下表区间的两个端点现均有 Lean 证明。下界使用互不重叠的连续单元块；每个块先验证左端权重的有理下界，再累加向下取整的精确多项式矩。其余单元的能量非负。表中的精度足以控制归一化分母，论文列出的更窄小数区间仍由独立整数程序复算。

| 模数 | 下窗口能量 | 上窗口能量 | Lean 下界证书 |
| ---: | ---: | ---: | --- |
| 40022 | [0.95, 1.001861] | [0.80, 1.001326] | [40022](../lean/paper/src/CertificateEnergyFloor40022.lean) |
| 90014 | [0.95, 1.001407] | [0.80, 1.000967] | [90014](../lean/paper/src/CertificateEnergyFloor90014.lean) |
| 90026 | [0.95, 1.002491] | [0.80, 1.000770] | [90026](../lean/paper/src/CertificateEnergyFloor90026.lean) |

第 7 节整数原函数的平方根及有符号除法可以先约去固定的二次幂。Lean 证明重写前后每个单元的两个整数端点相等。在三个原始窗口的全部 740 个带符号位移上，Python 也逐项得到相同端点。本机一次交错运行中，位移积分合计使用 CPU 19.26 秒，先前的原函数实现为 22.88 秒，默认弦线法为 15.93 秒。三项计时均只包含位移积分。[整数端点恒等式](../lean/paper/src/CertificatePrimitiveScale.lean)

### 第 7 节可复核的阈值与积分范围

三个原始窗口的阈值已有双侧 Lean 证明。$N=40022$ 时，$\delta_N$ 属于 $[0.198146934174, 0.198146959688]$；$N=90014$ 时属于 $[0.147566661566, 0.147566680567]$；$N=90026$ 时属于 $[0.147559412480, 0.147559431480]$。[三个阈值定理](../lean/paper/src/CertificateArchiveThresholds.lean)

对每个窗口，Lean 已核验下窗口首个完整物理段及其首个子区间的能量上下界。完整模型求和与下窗口能量求和均已有通用证明；三个窗口的全部逐段实例和论文所列更窄的 $Q$ 端点仍待核验。[首个物理段](../lean/paper/src/CertificateFirstCellMass.lean) · [首个子区间](../lean/paper/src/CertificateFirstSubcellMass.lean) · [能量求和](../lean/paper/src/CertificateLowerMeshSums.lean) · [模型积分求和](../lean/paper/src/CertificateModelEnvelope.lean)
