# Appendix app:K 的 Lean 形式化计划（2026-12-06）

## 0. 现状

- 数学证明：docs/archive/K-block-N2-attack-v2.md（referee 两轮核验通过），论文 Appendix app:K 已写入并编译。
- Lean 桥接层：lean/paper/src/KAppendix.lean 已构建成功（lake build KAppendix），内容：
  - KAppendixData：抽象 F 的支撑性质 supp F ⊆ [0, 2e^Ξ] 与闭式
    <K_N h,h> = Σ_{k≥1} 𝔖(kN) F(kN)；
  - KClosedFormIdentity：上述闭式的存在性命题；
  - KquadFormBlock_eq_zero_of_appendix：由闭式 + 2M<N + e^Ξ≤M 推出 K 块二次型为零；
  - KquadFormBlock_zero_on_band_of_appendix：打包成 ContourFinal 所需的 hKvan 形状。
- 该层只验证“支撑 + 闭式 ⇒ 消失”的逻辑，不验证闭式本身；闭式是 Appendix app:K 的解析核心。

## 1. Appendix app:K 的 Lean 化拆解

### S1. 定义与 F_h 的初等性质（Appendix 第 1 节）
需要新增：
- 带限剖面类：hhat : ℝ → ℂ，C^∞，紧支撑于 [-Ξ,Ξ]；
- L^+_x, L^-_x（对 ξ 的区间积分，含 complex power exp）；
- I_1^h(A), I_3^h(A)（improper integrals over (0,∞) / (0,A)）；
- F_h(A) = 2 Re I_1^h(A) − I_3^h(A)。
要证：
- 两个 Beta 恒等式（BetaIdentity.lean 目前只证了第三个；前两个需要 Möbius 替换 + improper integral）；
- I_1, I_3 收敛；F_h 实值；C^∞；supp F_h ⊆ [0,2e^Ξ]；F_h(0)>0；∫F_h=0；相位不变性。
依赖/可复用：Beta.lean、Beta5.lean、IntervalIBP.lean、Mathlib 的 intervalIntegral / MeasureTheory.integral。
估计：1500–3000 行；主要风险是 Mathlib 对 complex power 的 improper integral 与 differentiation under integral 的现成引理有限。

### S2. eta-尺度恒等式（Appendix 第 2 节）
需要新增：
- b_m, c_l, P_N(w), eta(w), B(L) 的定义；
- 求和界 B(L) ≤ C(log(eL))^3（初等数论/欧拉乘积估计）；
- Abel 正则化 eta_eps、一致 Abel 求和界 |Σ_{l≤L} c_l^eps| ≤ B(L)；
- ε→0、ρ→1 的控制收敛。
估计：1000–2000 行；可复用 H0Seven12SN.lean（S_N 的 Euler 乘积）与 Dirichlet.lean 系列，但 eta/P_N 的系数与求和界是新的。

### S3. Mellin 反演（Appendix 第 3 节）
需要：
- F_h 的 Mellin 变换 Ftilde_h(w) = ∫ F_h(A) A^{w-1} dA（在 Re w>0 全纯、竖带快速衰减）；
- Mellin 反演公式（对 C_c^∞ 函数）；仓库已有 MellinInversion1/2 与 MellinPow*，但都是特定核，需要一般版本或对本 F_h 的专门版本。
估计：500–1500 行；风险中等。

### S4. 围道平移与留数（Appendix 第 3 节）
需要：
- eta P_N 在 Re w>0 的全纯性与增长；
- 从 Re w<1 移到 Re w>1；ζ 在 w=1 的极点由 Ftilde_h(1)=∫F_h=0 消去；
- 逐项 Mellin 反演得到 Σ_k 𝔖(kN) F_h(kN)。
可复用：ContourShiftMellin.lean、H0Seven12Shift.lean（vertical contour shift）、ContourShiftGchi.lean 的模板；但被积函数是新的。
估计：500–1000 行。

### S5. 闭式与消失（Appendix 第 4 节）
- 由 S2–S4 得到 KClosedFormIdentity；
- 用已建好的 KAppendix.lean 推出 KquadFormBlock = 0。
估计：200–400 行（主要工作是把 S2–S4 的结论拼起来）。

### S6. sharpness（Appendix 第 5 节）
需要：
- N/2 < e^Ξ < N 情形：光滑 bump 剖面 h_eps，L_eps → c x，控制收敛，F_h(N) → 负常数；
- e^Ξ ≥ 2N/3 情形：Li–Liu v_N 的精确值 −c_φ𝔖(N)（v_N 的解析定义、L_x=Φ(x/N)、I_3(N)=c_φ）；
- 两情形覆盖 (N/2,∞)。
估计：2000+ 行；v_N 的精确计算是独立的大块（可能需要新的 Φ 积分恒等式）。

### S7. 带限 H^2(Γ_N) 延拓（Appendix 第 5 节）
需要：
- K 核的 Hilbert–Schmidt 估计（(5.1) 型逐点界 + 卷积积分收敛）；
- F_h(A) 对 hhat 的连续性（L^2 估计）；
- 光滑剖面稠密 + 两侧连续性。
估计：1000–1500 行。

**总计估计**：约 7000–15000 行新 Lean 代码，属于数月量级的分析形式化工程；不是一轮对话能完成的。

## 2. 与现有 Lean 定义的衔接（重要）

当前 KquadFormBlock 使用 KModel.KN（SN 的 tsum），而 SN 在围道 Re w≤1 上不可和，KModelVacuity 已记录：该定义在围道上恒为零，不能用于证明定理。新的 Appendix 证明使用的是 (2.12) 的解析延拓 KNc（KModelContinuation.lean 已定义 KNc、KNc212，并证明 KN=KNc 在合适区域）。

因此 S1 之前需要先做：
- S0.5：用 KNc 定义 K 块核与二次型（KkernelC / KquadFormBlockC），
  并证明它与论文的 E_N 模型一致（复用 KModelContinuation 的 KN_eq_KNc / KNc_eq_212）；
- 之后的闭式与消失定理对 KquadFormBlockC 陈述；
- 再把最终装配 ContourFinal 的 hKvan 换成由 KAppendix 推出的定理。
估计：300–800 行。

## 3. Appendix app:K 完成之后，还需要形式化什么

### 3.1 让论文主定理在 Lean 中无条件（当前目标的剩余）
1. hIntK：K 核的 KernelIntegrable（KModelVacuity 之后的正确核版本）。可仿照 ContourIntegrableP/D，用 K 核的增长估计（v2 的 HS 界可复用）。估计 300–800 行。
2. 最终装配：把 ContourFinal.T_N_quadForm_vanishes_on_band 的 hKvan 消去，得到无条件的带限坍缩定理（P/D/K 三块都在 e^Ξ<N/2 处理完）。估计 200–500 行。
3. 论文 Theorem 3.2 / Corollary 3.3 的 Lean 陈述与论文附录一致（KAppendix 模块已给出接口）。

### 3.2 论文其余部分（尚未开始，量级更大）
- Theorem 3.3（P−D 定量坍缩，thm:quant）：pairs 计数 + 核估计；未形式化。
- 第 4 节 HS 精确归约、Poisson 局部性（thm:HS、prop:poisson）：未形式化。
- 第 5 节变分上确界（thm:var）：未形式化。
- 第 6 节一般矩阵元恒等式（thm:identity）：未形式化。
- 第 7 节认证反例（thm:certified）：区间算术/数值认证，形式化成本很高。
- 第 8 节数值判定：属于计算，不是 Lean 定理。
- Li–Liu 黑箱中 Lemma 7.1/7.2、Prop 7.4（残差积分求值、精确范数）：未开始；只与论文数值部分相关，主坍缩定理不需要。

### 3.3 文档/论文
- 形式化完成前，论文末尾的 “Note on the formalisation” 已声明 K 块证明未形式化；
- 完成 S1–S5 后，可把该声明改为：“Theorem 3.2 的证明已在 Lean 中形式化（模块 KAppendix...）”；
- hIntK 与最终装配完成后，可声明无条件 Corollary 3.3。

## 4. 建议的执行顺序

1. S0.5（KNc 核）——先让新的 K 块对象正确；
2. S1（F_h 定义与性质）——最基础；
3. S3+S4（Mellin 反演 + 围道平移）——核心技术；
4. S2（eta-尺度恒等式）——与 S3/S4 可并行设计接口；
5. S5（闭式 + KAppendix）；
6. hIntK + 最终装配（得到无条件带限坍缩）；
7. S6/S7（sharpness 与 H^2 延拓）——完善定理的 sharpness/类覆盖；
8. 论文其余部分（可选，另行评估）。

## 5. 当前可交付的中间检查点

- [done] KAppendix.lean：接口 + 支撑 ⇒ 消失（已构建通过）。
- [done] S0.5：KNc 版本 K 块定义（KkernelC/KquadFormBlockC/KAppendixDataC/KClosedFormIdentityC）
  与消失桥接定理，已构建通过。
- [done] S1 部分：AppendixProfile、Lplus/Lminus、I1/I3、Fh 定义已写入并构建；
  已证明 Lplus/Lminus 的支撑（x >= e^Ξ 时为零）、I1（A >= e^Ξ）、I3（A >= 2e^Ξ）的消失，
  以及 Fh_eq_zero_of_exp_le / Fh_support_le（F_h(A) ≠ 0 ⇒ A <= 2e^Ξ）。
- [done] I3_eq_zero_of_nonpos（A <= 0 时 I3 = 0，空区间）。
- [done] KAppendixDataC.ofFh：由具体 F_h 与闭式假设构造 KAppendixDataC；
  KquadFormBlockC_eq_zero_of_closedForm：由 KClosedFormIdentityC 推出 K 块消失。
- [done] integral_star_profile 与 Lminus_eq_conj_Lplus：L^-_x = conj(L^+_x)（对复剖面），
  这是 I3 实值性的关键恒等式。
- [done] setIntegral_Ioo_comp_sub（(a,b) 上 x ↦ a+b−x 的积分替换）、
  star_cpow_neg_half（正实数的 y^(-1/2) 自共轭）、**I3_eq_conj（A>0 时 I3 实值）**。
- [done] Lplus_smul / Lminus_smul（L^+ 复线性、L^- 反线性）、I1_smul_unit、I3_smul_unit、
  **Fh_smul_unit（相位不变性，Appendix Prop. 1(d)）**。
- [done] 共轭剖面：Lplus_conj_profile、Lminus_conj_profile、I1_conj_profile、
  I3_conj_profile（I1/I3 在 hhat → conj hhat 下取共轭）与 Fh_conj_profile（F_h 不变）。
- [done] S2 系数对象起步：etaCoeff、PNcoeff（P_N 的系数，非零于平方自由奇且与 N 互素的 m）、
  cCoeff（eta P_N 的 Dirichlet 卷积），以及 etaCoeff_zero/one/two、PNcoeff_zero/one、cCoeff_one。
- [done] S2 局部因子：prime_squarefree、PNcoeff_prime（b_p = 1/(p−2)）与
  PNcoeff_prime_pow（b_{p^v}=0, v≥2）。
- [done] PNcoeff_two（偶数为 0）与 cCoeff_two（c_2 = −1）。
- [done] PNcoeff_even、etaCoeff_odd_prime（奇素数处 η 系数为 +1）、
  cCoeff_prime（奇素数 p 处 c_p = b_p + 1）。
- [done] etaCoeff_odd / etaCoeff_even（奇正数处 +1，正偶数处 −1）。
- [done] even_two_pow 与 cCoeff_prime_pow_two（v≥1 时 c_{2^v}=−1）。
- [done] odd_mul_nat、odd_pow_nat 与 cCoeff_prime_pow_odd（v≥1 时 c_{p^v}=1+b_p，p 为奇素数）。
- [done] PNcoeff_mul：互素、平方自由、奇且与 N 互素的 m,n 上 b_{mn}=b_m b_n。
- [done] PNcoeffR（实数版 b_m）与 PNcoeff_eq_ofReal（复系数是其强制转换），
  为求和界 B(L) 的实数分析做准备。
- [done] PNcoeffR_zero/one/nonneg，BsumR（B(L) 的实定义），BsumR_one、BsumR_nonneg。
- [done] PNcoeffR_le_one（0≤b_m≤1）与 BsumR_le_length（B(L)≤L+1）。
  注：线性界不足以控制 eta-尺度级数，仍需 B(L) 的 polylog 增长界；该界是
  Appendix 中列为初等外部输入的估计，下一阶段单独形式化。
- [done] BsumR_mono（B(L) 单调）与 BsummatoryPolylog（B(L) 的 polylog 增长界作为显式 Prop）。
- [done] Bsum（复版 B(L)）与 Bsum_eq_ofReal（复版是实版的强制转换）。
- [done] 零剖面：Lplus_zero_profile、Lminus_zero_profile、I1_zero_profile、
  I3_zero_profile、Fh_zero_profile。
- [done] **beta_first_mobius**（BetaIdentity.lean）：Möbius 替换 x = h t/(1−t) 把
  第一个 improper Beta 积分（0,∞）化为（0,1）上的积分，使用 Mathlib 的
  integral_image_eq_integral_abs_deriv_smul。这是证明 Beta 恒等式（一）（二）的关键第一步。
- [done] BetaIdentity.lean 中的 beta_ofReal_cpow_eq_exp / beta_ofReal_eq_exp_log：正实数的复幂
  写成 exp(log r · y)，用于复幂代数化简。
- [done] **beta_identity_first_improper / beta_identity_second_improper**：Li–Liu (4.2) 的
  前两个 Beta 恒等式（improper 版）；连同已有 beta_identity_third，三个 Beta 恒等式均已形式化。
- [done] **intervalIntegrable_beta_kernel**：Re u, Re v > 0 时 Beta 核
  t^(u−1)(1−t)^(v−1) 在 (0,1) 上区间可积（由 Mathlib 的 betaIntegral_convergent 直接得到）。
- [next] 用 Beta 核可积 + L^± 的界证明 I1/I3 收敛；
  然后 S2：eta-尺度恒等式（在 BsummatoryPolylog 假设下）；S1 收尾：F_h C^∞、∫F_h=0、F_h(0)>0。

## 6. 云端续作与完整剩余清单

给云端代理的完整交接（环境、依赖、逐项任务、验收条件、9 小时排程、已知坑）见
**[APPK-CLOUD-HANDOFF.md](APPK-CLOUD-HANDOFF.md)**。

现实预期：App K 剩余是 7000–15000 行、数月量级；一个通宵只能推进 S1 的一小部分。
每个任务完成后更新本文件与 docs/PROGRESS.md。
