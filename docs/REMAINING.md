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

## 二、Lemma 3.4：**(3.6)/(3.8)/(3.9) 已完成形式化**（2026-12-03）

> **2026-12-03 更新（目标完成）**：Lemma 3.4 的三部分已在 Lean 中形式化，全部模块
> `lake build` + `audit_all.py` 通过。终装定理：
> `Zchi_eq_logDeriv`（(3.6)）、`gchi_eq_lemma34`（(3.8)）、**`gchi_growth`（(3.9)，无残余假设）**。
> 完整验收记录与剩余假设逐条见 [`docs/LEMMA34-STATUS.md`](LEMMA34-STATUS.md)。

Lemma 3.4（GRH 之下）的三个式子现已对应到具体 Lean 声明：

- (3.6) `Zchi_eq_logDeriv`（`Lemma34Zchi.lean`）；
- (3.8) `gchi_eq_lemma34`（`Lemma34Identity.lean`）；
- (3.9) `gchi_growth`（`Lemma34ZeroGrowth.lean`，**无残余假设**）。

证明路线：GRH 由 `GRHAvailable.lean` 以定理提供 → `ZeroEnumeration`（(3.5) 条带计数）
→ `zeroCountUpTo_le` → `Zchi_eq_logDeriv` → `gchi_eq_lemma34`；
(3.9) 由逐项界 `norm_Zchi_term_le` 出发，按近/中/远三区求和
（`sum_inv_one_add_abs_sub_le`、`sum_far_le`），经 `summable_of_sum_le` 完成。

**剩余假设**（论文引用的标准结果，非本目标引入）：

1. `Lemma33Data`：completed 原特征 L 的 (3.4) Mittag-Leffler 展开 + 复 Stirling；
2. `heuler`：Euler 因子关系 `(L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）。

这两条都在 `docs/LEMMA34-STATUS.md` §三 逐条记录（含精确前置与 Mathlib 缺口分析）。
依赖 Lemma 3.4 的项：(7.2)、(7.3)、Prop 7.4 的算子侧、Thm 3.1/3.2/6.1 的围道平移与算子侧；
其中 Thm 3.1/3.2 的围道平移**部分形式化（截至 Round 158，与 Lemma 3.4 相互独立）**：
P 块围道求值完成、类限制接口已证（`ContourPBlock.PquadForm_eq_quadForm`、
`ContourAssembly.PNQuadFormIdentity_on_band`/`PN_collapse_on_band`）；D 块 `hD` 已是定理
（`ContourDMirror.hD_of_band`/`ContourAssembly.hD_on_band`）；`hadd` 代数部分已证，但条件依赖
三个块的 `KernelIntegrable`（Li–Liu Prop 5.3 型输入）；**K 块（定理 3.2）的数学证明已于 2026-12-06 完成**：正确阈值 `e^Ξ≤N/2`（旧 `N²/2` 为假，`v_N` 反例），证明见 `docs/archive/K-block-N2-attack-v2.md`；论文已按 N/2 修订；Lean 仍保留 `hIntK`、`hKvan` 显式假设（形式化未做）。逐条见 [`docs/LEMMA34-STATUS.md`](LEMMA34-STATUS.md) §三.D。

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
| Thm 3.1（$P_N$、$D_N$ 坍缩）| 算术核心 `Collapse`、`QuadForm`；`Operator.PN_collapse`；**`LogDerivEuler.lean` 已证 `LogDerivEulerExpansion`**（含 $\mathrm{Re}\,s>1$ 的绝对可和性）；**`BandVanishing.lean` 已证无权重版 $H(n)=0$（$e^\Xi<n$）** | 围道平移以 `PNQuadFormIdentity` 为假设；**带权版 $H(n)=0$ 已在 `BandVanishingWeighted.lean` 完成**：$1/(1+\sigma+it)=\int_0^\infty e^{-u(1+\sigma+it)}du$ + Fubini（`integral_integral_swap`，主导函数 $e^{-(1+\sigma)u}\|g(t)\|$），前提是 $g\in L^1$ 且 `FourierSupported Ξ g`、$n>e^\Xi$；这两条前提已由 `BandLimitedContour.lean` 从「Schwartz 密度带限」导出，且 $\Gamma_N$ 的双线形式（两线求和）也在那里 |
| Thm 3.2（$K_N$ 消失）| **数学证明完成（2026-12-06）**：正确阈值 `e^Ξ≤N/2`，精确闭式 `⟨K_N h,h⟩=Σ_{k≥1}𝔖(kN)F_h(kN)`，详见 `docs/archive/K-block-N2-attack-v2.md`；旧 `N²/2` 版本为假（`v_N` 反例）。Lean 侧仍为 `hKvan` 假设（未形式化） | 论文已更新；Lean 形式化待做 |
| Cor 3.3（$T_N$ 坍缩）| `Operator.T_quadForm_vanishes`；带限装配见 `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` | **P/D 已装配**（2026-12-06 Round 206）：P/D 可积性与 P 块 Fubini 识别均换成定理；仅剩 `hIntK`（K 块可积性）与 `hKvan`（K 块消失）。Round 207 已证 K 核 HS 一致界 `norm_KkernelC_uniform`，但 `KernelIntegrable` 仍未关闭（需 Gamma/zeta 可测性） |
| Thm 6.1（矩阵元恒等式）| 算术侧 `Identity.lambdaSum`、`Hexagon.modelSum` | `Hexagon.MatrixElementIdentity` 是带抽象 `pairing` 的陈述模板，不含算子；三块的证明依赖 3.1 与 3.2 |
| Thm 7.1（$(R)$ 的认证反例）| `Certified`、`Quant.not_IsR_of_certificate`、`QuadBound.variational_lower_bound`（抽象）| `deltaN` 的定义与严格上界；$Q$ 的严格包络；$\|T_N\|$ 作为算子范数；把 6.1 推广到分段线性测试函数 |

这两块不依赖 Lemma 3.4，现已都完成：`LogDerivEulerExpansion`（`LogDerivEuler.lean`）与带限消失（`BandVanishing.lean` 无权重、`BandVanishingWeighted.lean` 带权）。

## 五、$(R)$ 的 $\delta_N$ 包络（**已完成**）

`Certified.lean` 的 `normT`、`delta` 是任意实变量；原先 Lean 里没有
$\delta_N=\sqrt{\mathfrak S(N)/N}(\log N)^{3/2}$ 的定义。**现在已定义并证出三个上界**（`DeltaN.lean`）：

- `deltaN N = √(𝔖(N)/N) · (log N)^{3/2}`；
- `deltaN 90014 < 0.16`、`deltaN 90026 < 0.16`、`deltaN 40022 < 0.19879`；
- 对应的 `certified_*_deltaN` 把证书从"两个数值假设"减为"一个"（只剩 $\|T_N\|$ 的下界）。

这两个数值输入都是**在 Lean 里证出来的**，没有外部假设：

1. `log 90014 < 11.41`、`log 40022 < 10.6`：由 `Real.exp_one_gt_d9` 与 `exp` 的四项 Taylor 下界；
2. `C₂ ≤ 0.6628`：由 $C_2=\exp(\sum_p\log(1-(p-1)^{-2}))$、对数项非正、只需算到 $p\le 47$ 的有限乘积（`norm_num` 得 0.66278…）。

注意这三个上界比论文的印刷区间**粗**（例如 90014 用 0.16 而非 0.147566…），这是为了绕开对 $\log$ 的 $10^{-9}$ 级高精度计算；它们仍与 $\|T_N\|$ 的下界不相交。$Q$ 的严格包络（对 $L'/L$ 的区间算术）仍未在 Lean 里做。

## 六、仍然关闭的路线

- **无条件化** —— 等价于在 GRH 下证明哥德巴赫，见 `docs/S-HYPOTHESIS.md` 第五节。
- **Lemma 3.4 之前的 (7.2)/(7.3)、Prop 7.4、Hexagon Thm 6.1 的算子侧**。
  这里的 (7.2)/(7.3) 是 Li–Liu **Lemma 7.1** 中的两个 GRH 围道恒等式（不是 Lemma 7.2）；
  Lemma 7.2 的 (7.5)/(7.6) 已完成。Prop 7.4 不是数值项：App K 的 sharpness 情形 (ii)
  需要它的 Riesz 向量，故它位于 App K 的关键路径上。