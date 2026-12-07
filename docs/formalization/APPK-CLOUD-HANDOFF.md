# Appendix app:K 云端续作交接与完整剩余工作清单

日期：2026-12-06。
仓库：https://github.com/tokg-venv/goldbach-liu-structural
最新代码提交（写作时）：ce4d030，Round 205，AUDIT PASSED。
本文档是给云端 Codex/其他代理的交接文件；所有路径相对仓库根目录。

> 本文第 3 节保留 Round 205 制定的 K1–K15 任务顺序、证明思路和验收标准。逐项定理与完成状态见[当前进度表](../PROGRESS.md)；K3 的最优原点正则性见[附录 K 路线](K-appendix-plan.md#k3-的原点正则性)。
> 推论 3.3 的最终装配已经消去 `hIntK`、`hKvan`。对任意两条开 Beta 竖线及 $N≥2$，整个剩余算子的带内压缩为零当且仅当 $e^Ξ≤N/2$。两条线可以重合。阈值以上可让见证的第二分量恒为零。[六项可积性](../../lean/paper/src/ContourIntegrableKTwo.lean)、[完整二次型](../../lean/paper/src/ContourClosedBand.lean)、[压缩的充要条件](../../lean/paper/src/ContourSingleLineThreshold.lean)。

## 0. Round 205 制定计划时的工作量预估

Appendix app:K 的完整形式化不是“一个通宵”能做完的。按 docs/formalization/K-appendix-plan.md
的估计，剩余部分约 7000–15000 行新 Lean 代码，属于数月量级的分析形式化工程。
云端 9 小时最多能可靠推进一两个子里程碑（最现实的是 S1 的收敛性与 F_h 的基本性质）；
“到明早 9 点把 App K 全部跑完”不现实，请不要这样承诺。

本清单的目的：让云端代理不需要重新理解背景，就能持续、可验证地推进；
每个任务都给出验收条件，做完一项就提交、更新状态。

## 1. 环境与命令

### 1.1 依赖（重要）

仓库不跟踪第三方 GRH 工件与 Mathlib。lean/paper/lakefile.toml 里写的是：

    require mathlib: path = ../grh-lean/grh/.lake/packages/mathlib
    require GRH:    path = ../grh-lean/grh-compact

云端初始化（在 lean/ 目录下）：

    git clone https://github.com/lsernau/grh-lean.git grh-lean
    cd grh-lean/grh && lake exe cache get && lake build
    cd ../grh-compact && lake build
    cd ../../paper && lake build

Lean 版本 v4.35.0；Mathlib 需要 grh-lean 固定的提交（项目记录为
56a005855ea17e0b0958f73ec801ae140b0a1679；以 grh-lean 的 lakefile 为准）。
如果云端用不同的 Mathlib 路径，改 lean/paper/lakefile.toml 的 require 路径，不要改代码。
首次完整构建可能需要数小时；之后增量构建通常几分钟。

### 1.2 日常构建

    export PATH=$HOME/.elan/bin:$PATH
    cd lean/paper
    lake build KAppendix        # 只构建 App K 模块
    lake build BetaIdentity     # 只构建 Beta 模块
    cd .. && python3 audit_all.py   # 审计：禁止 sorry/axiom 等

### 1.3 提交门禁（必须）

    cd lean
    ./commit.sh /path/to/message.txt

commit.sh 会：全量 lake build -> python3 audit_all.py -> git add -A -> commit -> push。
任何一步失败都不会提交。全量门禁在健康机器上约 10–20 分钟；本机曾因负载跑 1.5 小时。
提交信息格式参考 docs/PROGRESS.md 的 Round 记录；中英文均可，但要写清楚模块与内容。

## 2. 当前状态（已完成，可作为继续工作的地基）

### 2.1 Lean 文件

- lean/paper/src/KAppendix.lean（App K 主模块，约 940 行）
  - KkernelC / KquadFormBlockC：用 KModelContinuation.KNc（2.12 解析延拓）定义的 K 块核与二次型；
  - KAppendixDataC / KClosedFormIdentityC：抽象闭式数据与存在性命题；
  - KquadFormBlockC_eq_zero_of_appendix / KquadFormBlockC_zero_on_band_of_appendix：
    由支撑 + 闭式推出 K 块消失（这是最终装配要用的桥）；
  - AppendixProfile、Lplus、Lminus、I1、I3、Fh 的定义；
  - 已证：L± 的支撑消失、I1 在 A>=e^Xi 消失、I3 在 A>=2e^Xi 消失、Fh 支撑上界；
  - 已证：I3 实值（I3_eq_conj）、L±/I1/I3/Fh 的相位不变性、共轭不变性、零剖面消失；
  - S2 系数层：etaCoeff、PNcoeff、cCoeff、PNcoeffR、BsumR、Bsum、BsummatoryPolylog，
    以及素数/素数幂/乘性等局部因子结果。

- lean/paper/src/BetaIdentity.lean（约 210 行）
  - beta_identity_third；
  - beta_first_mobius（Möbius 换元 x = h t/(1-t)）；
  - beta_ofReal_cpow_eq_exp / beta_ofReal_eq_exp_log（正实数复幂的指数化）；
  - beta_identity_first_improper / beta_identity_second_improper（(4.2) 前两个）；
  - intervalIntegrable_beta_kernel（Beta 核区间可积）。

- 其他相关模块：KModelContinuation.lean（KNc）、ContourFinal.lean（最终装配的 hKvan 形状）、
  H0Seven12SN.lean（S_N 的 Euler 乘积与 P_N 已有的部分结果）、PNProd.lean（P_N 定义）、
  MellinInversion1/2.lean、MellinPow*.lean（Mellin 反演/衰减的既有工具）、
  H0Seven12Inv/SN/Zeta/Shift/Full/Diag.lean（Lemma 7.2 完整链、Mellin 反演与围道平移模板）。

### 2.2 论文

docs/paper/main.tex 的 Appendix app:K 已写入并编译（docs/paper/main.pdf 已跟踪）；
末尾 “Note on the formalisation” 仍写着 App K 证明未形式化（约 line 1679）。
在 S1–S5 全部完成前不要删除这个声明；完成后再更新。

### 2.3 Li–Liu 已有形式化（不要重复做）

- **Lemma 7.2 已完整形式化**（Rounds 99–114）：(7.4)(7.5)(7.6)(7.7)(7.8)(7.9)(7.10)(7.11)(7.12)
  全部落地；终装定理是
    H0Seven12Full.seven12_double_contour_eq  (I_N(Φ) = -c_phi * S(N))
    H0Seven12Diag.seven5_double_contour_eq   (D(N) 对角积分)
  相关模块：Beta5, MellinModel*, H0Seven12*, MellinPow*, MellinBundle, H0Seven12Inv/SN/Zeta/Shift/Full。
  这些是 Li–Liu 主定理的组件，不是 App K 新做的；不要再从头证一遍。

- **Lemma 7.1 的解析部分已完成**：衰减估计 (7.1) 是 MellinDecaySix.norm_mellin_decay_six；
  更强六阶衰减 (7.9) 在 H0DecayNine/H0Seven12 系列。
  但 Lemma 7.1 中 GRH 下的两个围道恒等式 (7.2)/(7.3) 仍未做（依赖 Lemma 3.4/围道平移），
  它们不属于 App K 的关键路径。

- **Prop 7.4 未形式化**：它是 Li–Liu 的 Riesz 向量/精确平方范数，需要条带 Hardy 空间；
  它与 App K 的 sharpness 情形 (ii) 直接相关（见 K14），不是纯数值装饰。

### 2.4 审计状态

最近一次门禁：AUDIT PASSED，1002 reports / 999 declarations，0 unexpected axioms，无 sorry。

## 3. Appendix app:K 剩余任务（按依赖顺序）

任务编号与 docs/formalization/K-appendix-plan.md 对应；每个任务给出目标、关键 Lean 定理、
验收条件、文件与量级估计。

### K1. 剖面的范数界与 L± 的线性界

目标：从 AppendixProfile 得到显式 M，使 |hhat xi| <= M，并证明
  exists C, forall x, norm (Lplus Xi alpha beta hhat x) <= C * |x|
（Lminus 同理，因为 Lminus 只是共轭剖面）。

建议：给 AppendixProfile 增加 field bound : exists M >= 0, forall xi, norm (hhat xi) <= M；
或者直接从 smooth + compact + support 证明（更好但更慢）。
然后对每个 sigma 估计区间 Icc(-Xi, min Xi (-log x)) 上的积分：
用 norm_integral_le_integral_norm、积分常数界、区间长度 <= 2Xi、
exp((1+2 sigma) xi) <= exp((1+2 max |alpha| |beta|) Xi)。

关键定理名建议：profile_bound、norm_Lplus_le、norm_Lminus_le。
验收：lake build KAppendix 通过；新定理无 sorry/axiom；
估计量级 300–600 行。

### K2. I1 / I3 的收敛性（可积性）

目标：证明 I1、I3 的被积函数在积分区域上可积，从而定义不是垃圾值。

关键事实：
- 由 K1，|Lminus x * Lplus (x+A)| <= C^2 x (x+A)（在支撑内）；
- 核 x^(-1/2)(x+A)^(-1/2) 在 (0,inf) 上可积（x=0 端 x^(-1/2)，无穷端 x^(-1)）；
- I3 核 x^(-1/2)(A-x)^(-1/2) 在 (0,A) 上可积，且 A^{-1} 倍 Beta 核；
- BetaIdentity.intervalIntegrable_beta_kernel 给出 Re u, Re v > 0 时 (0,1) 上的可积性。

建议路径：
1) 先用换元 x = A t/(1-t) 把 I1 的核变成 (0,1) 上的 Beta 核；
2) 用 intervalIntegrable_beta_kernel 和 Mathlib 的换元可积性引理；
3) 对 I3 用 x = A t 缩放；
4) 再用积分的范数不等式和 K1 把 L± 因子并入有界常数。

关键定理名建议：integrableOn_I1_kernel、integrableOn_I3_kernel、
integrableOn_I1_integrand、integrableOn_I3_integrand。
验收：新定理通过；不改变 I1/I3 的定义（当前定义就是集合积分，可积性证明即可）。
估计量级 400–800 行。

### K3. F_h 的 C^infinity 与端点光滑性

目标：ContDiffOn R top (fun A => Fh Xi alpha beta hhat A) (Ici 0)（或在整个 R 上延拓为 0）。

建议顺序：
1) 分别证明 Lplus 在 x 上分段 C^infinity：x in (0, e^(-Xi)) 时上限是 -log x，
   x >= e^(-Xi) 时上限是 Xi；在分界点用两侧极限；
2) 对 I1 的被积函数在 A 上求导，用控制收敛（dominated convergence）在紧区间上逐阶求导；
3) I3 需要对 x 与 A 两个变量处理；建议先证 C^1 再迭代到 C^k（对任意 k），
   或者只证需要的 C^2/C^3（后续 Mellin 反演只需 C_c^infinity，但可先弱化）。
4) 端点 A=0 与 A=2e^Xi 的平坦性可分开处理。

关键定理名建议：contDiffOn_Lplus、contDiffOn_I1、contDiffOn_I3、contDiffOn_Fh。
验收：至少 ContDiffOn R 1 或 2；若只能做 C^1，在文档中明确记录并保留后续 TODO。
估计量级 600–1200 行，是 S1 中最难的一项。

### K4. F_h(0) > 0（h != 0）

目标：hhat != 0 时 Fh Xi alpha beta hhat 0 > 0。

路径：
- I3 在 A=0 时为空区间，I3=0（已有 I3_eq_zero_of_nonpos）；
- I1(0) = integral over x>0 of x^(-1) * Lminus x * Lplus x；
- 用 Lminus = conj Lplus，得被积函数 = x^(-1) * |Lplus x|^2（实数，非负）；
- 需要证明 Lplus 不恒为零：hhat 非零 + 支撑在开集上 => 存在开区间 Lplus != 0；
  可用 C^infinity 或连续性 + 某点非零；这一步与 K3 有重叠，可先做较弱版本。

关键定理名建议：Fh_zero_pos。验收：定理通过；估计量级 300–600 行。

### K5. mean zero：integral F_h = 0

目标：integral over A in (0,inf) of Fh A = 0。

路径（按论文）：
- 定义 J = integral over x in (0,e^Xi) of x^(-1/2) * Lminus x；
- 用 Fubini/Tonelli 证明 integral I1(A) dA = (1/2) * normSq J；
- integral I3(A) dA = normSq J；
- Fh = 2 Re I1 - I3 => 积分为 0。

关键难点：二维 Fubini（x,A）与可积性；K1/K2 提供了支配界，但需要仔细写
Integrable 与 integral_integral 交换。建议先证二维联合可积，再用 Fubini。
关键定理名建议：integral_I1_eq_half_normSq_J、integral_I3_eq_normSq_J、integral_Fh_eq_zero。
验收：定理通过；估计量级 800–1500 行。

### K6（可选）. Prop 2.1 的二次型恒等式

论文 Proposition prop:F 的第一条把 F_h(A) 写成 K_- 的二次型。当前 closed-form 路线
不一定需要它（可以直接用 I1/I3 的 Beta 表示）；若云端时间充裕再做，否则标记为 optional。

### K7. eta 函数与 Abel 正则化

目标：定义 eta(w)=sum (-1)^(n-1) n^(-w)（Re w>0）及其 epsilon 正则化
etaEps(w)=sum (-1)^(n-1) exp(-eps n) n^(-w)，证明：
- Re w>0 时收敛；
- eps -> 0 时点态收敛到 eta，且有 uniform bound |etaEps(w)| <= C(1+|w|)；
- 若不想从头证，可先用 etaCoeff 的 tsum 定义 + Mathlib 的 Dirichlet 级数工具，
  但要保证与论文的 eta 定义一致。

关键定理名建议：etaEps、etaEps_tendsto、etaEps_bound。
估计量级 500–1000 行。

### K8. c_l 的求和界与 B(L) 的 polylog 界

已有：PNcoeffR、BsumR、BsummatoryPolylog（作为 Prop）、PNcoeffR_le_one、BsumR_le_length。
还需要：
1) 证明 |sum_{l<=L} c_l| <= BsumR N L（论文用内层交错和 in [0,1]）；
2) 证明 BsummatoryPolylog N（这是外部初等数论输入，当前未证）；
   可走 b_m <= 3^omega(m)/m 与 divisor-sum 估计；也可以先用显式假设接入 eta 恒等式，
   但最终必须证明，否则 App K 不完整。

关键定理名建议：cCoeff_partial_sum_le、BsummatoryPolylog_proof。
估计量级 500–1500 行，数论估计部分风险较高。

### K9. 正则化核 K^(epsilon,rho) 与逐项 Beta 表示

目标：按论文定义密度 -S(N) 2^(w-1) (1-rho 2^(w-1))^(-1) etaEps(w) P_N(w)，
构造核 K^(eps,rho)，并证明其二次型等于
  -S(N) sum_j rho^j 2^(-(j+1)) sum_l c_l^eps Fh(N l / 2^(j+1))。

这是 S2 的核心，需要：KModelContinuation 的 KNc 表示、Beta 表示、
对 j 和 l 的双重级数的绝对收敛与 Fubini。
估计量级 1500–3000 行，是整个 App K 最重的部分之一。

### K10. eps -> 0、rho -> 1 的控制收敛

目标：从 K^(eps,rho) 的二次型取极限得到 Lemma A（eta-scale identity）。
需要 K7 的 uniform bound、K8 的 B(L) 界、Fh 的 sup/TV 界（K3/K5 支撑与光滑性），
以及在紧 contour 上的 dominated convergence。估计量级 800–1500 行。

### K11. Mellin 反演（Lemma B）

定义 Ftilde(w)=integral Fh(A) A^(w-1) dA，证明在 Re w>0 全纯、竖带快速衰减，
并对 Fh 应用 Mellin 反演。Mathlib 已有：
Mathlib/Analysis/MellinInversion.lean 的 mellinInv_mellin_eq；
仓库已有 MellinInversion1/2、MellinPow*、MellinDecay* 可复用；
H0Seven12Inv/Full 里已经有一套把 Mellin 反演 + 围道平移接到 S_N 的完整模板，优先复用。
估计量级 800–1500 行。

### K12. 围道平移与留数（Lemma C、Theorem closed）

从 Lemma B 的 c>1 移到 c0 in (0,1)，再移到 c1>1；zeta 在 w=1 的极点由
Ftilde(1)=integral Fh=0（K5）消去；然后逐项 Mellin 反演得到
  <K_N h,h> = sum_{k>=1} S(kN) Fh(kN)。
可复用 ContourShiftMellin / ContourShiftGchi / H0Seven12Shift 的模板。
估计量级 800–1500 行。

### K13. 闭合到 KClosedFormIdentityC 与 K 块消失

把上面的闭式包装成 KClosedFormIdentityC，调用已有的
KquadFormBlockC_eq_zero_of_closedForm / KquadFormBlockC_eq_zero_of_appendix，
替换 ContourFinal 里的 hKvan 假设。估计量级 200–500 行。

### K14. sharpness（Theorem sharp）

情形 (i)：N/2 < e^Xi < N，构造 bump 剖面 h_eps，证明 L_eps -> c x 且有控制界，
  Fh_eps(N) -> -c^2 * integral_{N-e^Xi}^{e^Xi} x^(1/2)(N-x)^(1/2) dx < 0；
情形 (ii)：e^Xi >= 2N/3，取 Li-Liu 的 Riesz 向量 nu_N，证明
  F_{nu_N}(N) = -c_phi（需要 L_x = Phi(x/N)、I3(N)=c_phi 的精确计算）。
  **前置**：Prop 7.4（Riesz 向量/精确平方范数）在 Lean 中尚未形式化；这是 K14 的关键依赖，
  需要先补条带 Hardy 空间或直接构造 nu_N。
这是独立的大块，估计 2000–4000 行；不要与 S1/S2 混在一起做。
数学侧的证明见 docs/archive/K-block-N2-attack-v2.md（Prop 3.1/7.1）与 docs/archive/K-block-special-tests.md；
Lean 侧仍需按上面前置补。

### K15. H^2 延拓（Lemma HS、Lemma cont）

证明 K 核的 Hilbert-Schmidt 界、Fh(A) 对 hhat 的连续性、光滑剖面稠密、
把 Theorem closed 延拓到论文的 band-limited H^2(Gamma_N) 类。
估计量级 1000–2000 行。

## 4. App K 完成之后还要做什么

### 4.1 让论文主定理在 Lean 中无条件（当前目标的剩余）

1. hIntK：`ContourIntegrableK.kernelIntegrable_KkernelC` 已证明开 Beta 区域的解析延拓 K 核可积。
2. 最终装配：用 Theorem 3.2 消去 `ContourFinal.T_Nc_quadForm_vanishes_on_band` 的 hKvan，
   得到无条件的带限坍缩定理（P/D/K 三块在 e^Xi < N/2 处理完）；估计 200–500 行。
3. 更新论文 formalisation caveat，声明 Theorem 3.2 / Corollary 3.3 已形式化。

### 4.2 论文其余部分（尚未开始，量级更大）

- Theorem 3.3（P-D 定量坍缩，thm:quant）：pairs 计数 + 核估计；1000–3000 行。
- 第 4 节 HS 精确归约、Poisson 局部性（thm:HS、prop:poisson）：2000–4000 行。
- 第 5 节变分上确界（thm:var）：1500–3000 行。
- 第 6 节一般矩阵元恒等式（thm:identity）：1000–2000 行。
- 第 7 节认证反例（thm:certified）：区间算术/数值认证，3000+ 行且风险高。
- 第 8 节数值判定：计算，不是 Lean 定理。
- Li–Liu 黑箱的当前真实状态（见 §2.3）：Lemma 7.2 已完整形式化；Lemma 7.1 的解析部分
  (7.1)/(7.9) 已完成，其 GRH 围道恒等式 (7.2)/(7.3) 未做；Prop 7.4 未形式化。
  Lemma 7.1/7.2 不是主坍缩定理的依赖，但 **Prop 7.4 是 App K sharpness 情形 (ii) 的依赖**，
  不要把它当成“纯数值、可跳过”的项。

### 4.3 文档/论文

- 每完成一个 S 阶段，更新 docs/formalization/K-appendix-plan.md 与 docs/PROGRESS.md；
- 形式化完成后，修改 docs/paper/main.tex 末尾 caveat（当前 line 1679）；
- 保持 docs/K-BLOCK-STATUS.md、docs/LEMMA34-STATUS.md、docs/REMAINING.md 同步。

## 5. 给云端 9 小时冲刺的建议排程

不要试图 9 小时做完 App K。建议目标：完成 S1 的 K1+K2，最多再碰 K3 的一部分。

0:00–1:00 环境：clone 依赖，lake exe cache get，lake build，audit；确认基线 ce4d030 可过。
1:00–3:30 K1：AppendixProfile 的界 + norm_Lplus_le/norm_Lminus_le；每次编译 + audit。
3:30–6:00 K2：I1/I3 核与 integrand 可积性；用 intervalIntegrable_beta_kernel。
6:00–8:00 K2 收尾或 K3 的第一步（ContDiffOn Lplus 或 I1）。
8:00–8:45 全量 gate，提交，更新文档。
8:45–9:00 写交接：已完成/未完成/下一个任务。

每完成一个定理就 commit（或至少每 3–4 个定理过 gate），不要攒到最后。
如果 6:00 前 K1 还没过 gate，停止扩展，先把已有结果提交并记录阻塞点。

## 6. 硬性规则与已知坑

1. 禁止 sorry / admit / 自定义 axiom / native_decide / unsafe；审计脚本会失败。
2. autoImplicit = false：所有变量必须显式声明。
3. 求和记号用 sum x ∈ s, f x，不要写 sum x in s（Lean 4 会报 unexpected token in）。
4. 不要用 read 工具重写大文件：read 会截断大文件，写回会丢内容。改文件用 edit 或 Python。
5. 不要制造跨模块重名 theorem/lemma：audit_all.py 的缺失检查会把重复名误判为 missing，
   导致 AUDIT FAILED。新增名字前先 grep 全部 src/*.lean。
6. 不要在 doc comment 里让一行以 theorem 或 lemma 开头：audit 的逐行提取会把它当成声明，
   产生未知常量（本项目已踩过，见 ContourPIdent.lean 的修复）。
7. 改靠前的模块代价很大（Mellin 链约 45 个模块，MellinPow31 单文件十几分钟）。
   新引理尽量放在链末尾的新模块（例如 import MellinBundle），不要改 MellinIterate / IntervalIBP2。
8. Mathlib 路径：lean/grh-lean/grh/.lake/packages/mathlib；grep 前先 ls 确认路径存在，
   不要把 2>/dev/null 吞掉的空结果当成“Mathlib 没有”。
9. 本机曾因 Spotlight 索引 .lake + WeChat 100% CPU + swap 12GB 导致构建极慢；
   云端不受影响，但本地调试时注意。
10. 论文 docs/paper/main.tex 是已完成并编译的；除非要更新 formalisation 声明，否则不要动。
11. commit.sh 会 git add -A：提交前确认没有临时文件/大文件；不要把 .lake 或依赖目录加进来。

## 7. 交付检查清单（云端代理完成时）

- lake build 全量通过；
- python3 audit_all.py 输出 AUDIT PASSED，0 unexpected axioms，无 sorry；
- 所有新定理都有文档注释或至少在 PROGRESS/plan 中有记录；
- 没有修改论文正文（除非明确要更新 caveat）；
- git status 干净，提交已 push 到 origin/main；
- 在 docs/formalization/K-appendix-plan.md 末尾写：本轮完成项、未完成项、下一任务、
  任何阻塞点（含具体错误信息）。

## 8. 一句话总结

App K 的骨架、Beta 恒等式、系数层已经就位；接下来是 S1 的收敛/光滑/均值/正性，
然后 S2 eta 恒等式、S3 Mellin 反演、S4 围道平移、S5 闭式，最后 S6 sharpness、S7 H^2；
App K 之后还有 hKvan 的最终装配和论文其余五节。按现实速度，这是数月工程，
9 小时只能完成 S1 的一小部分；请以“每步可验证、可提交”为原则推进。

当前机器核验的光滑带限 K 块闭式与消失见 `KAppendixClosed.lean`、`KAppendixVanishing.lean`。旧轮次中的 `hKvan` 任务见 `KquadFormBlockC_vanishes_at_half` 及带限装配 `T_Nc_quadForm_vanishes_of_band`。

## K14 阈值严格性与指定向量

在两条不同的开 Beta 竖线上，`exists_nonzero_KquadFormBlockC_above_half` 对每个 `N ≥ 2` 和 `exp Ξ > N/2` 给出光滑带限非零见证。构造把非负光滑密度放入较窄频带，使中点卷积严格为正，只有第一项奇异级数有贡献。

对 `N ≥ 3`、`exp Ξ ≥ 2N/3` 和支撑于 (1/3,2/3) 的光滑实对称窗口，`KAppendixRiesz.lean` 构造论文指定的频域剖面，验证其 Hardy 权重公式，并证明 L⁺(x)=Φ(x/N)、I₁(N)=0、I₃(N)=cφ、F(N)=−cφ。整个带符号 K 二次型为 +𝔖(N)cφ。第 7 节的 Riesz 对偶与平方范数是另外的命题。


## K15 带限 H² 延拓

`KAppendixHardyExtension.lean` 的 `KquadFormBlockC_closed_form_L2` 和 `KquadFormBlockC_vanishes_at_half_L2` 直接计算原定义的迭代积分。输入是任意平方可积的复角频率剖面，带外几乎处处为零，两条竖线取同一剖面的迹。消失阈值包含等号。

- `memLp_KkernelC_two` 在整张竖线乘积上证明核平方可积。Euler–Maclaurin 余项是指数加权分数部分的傅里叶变换，Plancherel 给出所需的 zeta 均方界。`norm_KquadFormBlockC_le_L2` 给出仓库二次型对任意两条 L² 线数据的范数估计。
- `continuous_Fh_L2` 与 `continuous_K_closed_series_L2` 控制闭式右侧。`mem_closure_smoothProfiles` 通过对正交补测试，证明截于同一频带的光滑剖面稠密。
- `bandLineL2_ae` 对齐两条轮廓迹的傅里叶变换归一化，`exists_continuous_KquadFormBlockC_L2` 证明轮廓二次型只依赖 L² 等价类。
