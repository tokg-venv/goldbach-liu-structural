# t2/report.md — AP$(\theta,\delta)\Rightarrow(S)$ 归约定理：判决报告

**任务**：task-69　**日期**：2026-11-27　**执行**：t2　**写入目录**：t2/
**必读已读**：h8/report.md（损失分解与"两支之差"教训）、rig1/report.md（§0.1 主定理 (6.1)、§3.2、§5、§6.1）、docs/structural-results-compendium.md §1、§2.2、§4.4、§4.7、paper Thm 6.1（L1772）与 Thm 7.1（L2599）及 Lemma 7.5（L2637）。
**口径纪律**：论文口径 $g_\chi$；未构造 $D_N$（本报告是解析归约，无算子数值管线）；没有用 Dirichlet 级数代真围道；没有用 batch_PN。$\delta_N(30030)=0.4323102395875476$、六点基线 $\|T_N\|=0.62103/0.55377/0.37165/0.33817/0.28433/0.34845$ 只作对照，不进入证明。

---

## 0. 结论先行（判决）

> **【判决：归约形式上可证，但空洞；不存在非空洞的 AP(θ,δ)（θ≤1）使 (S) 成立。】**
>
> 1. **正面的定理（本报告证出）**：对恒等式 (rig1 定理 6.1) 的**分离支撑族**（交叉块），矩阵元有**精确分解**
>    $$\langle T_Nv_g,v_f\rangle=\underbrace{\frac1N\sum_{(m,N)=1}\Lambda(m)f\!\left(\frac mN\right)\big[\varepsilon_+(m)-\varepsilon_-(m)\big]}_{:=\mathfrak A\ (\text{AP 项})}\;+\;\underbrace{\frac1\varphi\sum_m\Lambda(m)\tfrac{m}{N}\,f h-\sum_{k\ge1}\mathfrak S(kN)J(k)}_{:=\mathfrak M\ (\text{模型项，显式、无假设})}$$
>    其中 $\varepsilon_\pm$ 是两支加权 AP 和对**积分主项** $(N/\varphi)\int g$ 的偏差，$h(u)=\sum_\ell[g(u+\ell)-g(\ell-u)]$。于是 $|\mathfrak A|\le 6\delta\,(N/\varphi)\|f\|_1\|g\|_1$。由此得到**交叉块归约定理**（$b_g\le N^{1/\theta-1}$）：
>    $$\mathrm{AP}(\theta,\delta)+\mathrm{GRH}(N)+[\text{模型引理 }|\mathfrak M|\le C_2\delta_N\|v_f\|\|v_g\|]\ \Longrightarrow\ \|P_{F}T_NP_{G}\|\le C\delta_N .$$
> 2. **空洞性（主判决）**：归约所需的 AP 精度为
>    $$\delta_{\rm req}(N,b_g)\;=\;c\,\frac{\varphi(N)\,\sqrt{\mathfrak S(N)}\,(\log N)^{3/2}}{N^{3/2}\,b_g},\qquad b_g=\max\mathrm{supp}\,g,\quad \theta=\frac{\log N}{\log(b_gN)},$$
>    而任何**真实**的 AP 等分布假说，其相对精度不可能低于 AP 误差的内在（二阶矩）尺度 $\delta_{\rm true}\asymp\sqrt{\varphi(N)\log(b_gN)/(b_gN)}$。二者之比
>    $$\frac{\delta_{\rm true}}{\delta_{\rm req}}\;\asymp\;N\,\frac{\sqrt{b_g\log(b_gN)}}{\sqrt{\varphi(N)\mathfrak S(N)}\,\log^{3/2}N},$$
>    在 $b_g\ge1.9$（$\theta\le0.95$）时已是 **$\gtrsim10^2$ 倍**（按 (5.1) 的显式常数；乐观形状常数下为 24，表见 §6），$b_g=3\times10^5$ 时达 $10^6$ 以上，且随 $b_g$ **无界增长**（等价地：随 $\theta\downarrow0$ 无界变坏）。**所以：为证 (S) 所需的 AP(θ,δ) 本身就是假的（概率意义；对固定模数甚至可由误差项振荡严格否定）——归约至多是"从假命题推真命题"的空洞归约。**
> 3. **第二缺口**：恒等式只覆盖**分离支撑**（交叉块）；对角（重叠支撑）块不在族内，其范数 $\|T_{LL}\|=0.015$、$\|T_{HH}\|=0.378$（$N=2986$，引用结构汇编 §2.2）$=63\%\|T_N\|$。这部分只能由**模型估计**（无条件、无 AP）控制，本报告未给出该引理。
> 4. **可引用的一句话**（§9）：*(S) 不能由任何单点 AP 等分布推出；恒等式的算术侧要的是两支 AP 和的**差**，而单点 AP 只控制每支的偏差——用后者控制前者需要比 AP 误差自身尺度细 $\gtrsim\sqrt{b_g}$ 倍的精度。(S) 真正缺的是一个两点（双线性）相关估计，它已是 (S) 的结论本身，而不是可独立假设的等分布公理。*

**判据判决：归约未证成（不是"没证出"，而是"证明了只能空洞地证出"）。** 这本身是信息：(S) 需要的是比 GRH/AP 强得多的、且**形态不同**的算术输入。

---

## 1. 设置、(S) 的门槛换算、归约目标

### 1.1 沿用 rig1 §1.1 的全部记号

$N$ 偶 $>e^{10}$，$\alpha=1/\log N$，$\beta=1/8$，$\Delta=\beta-\alpha$，
$$S_N=\{s:\alpha<\Re s<\beta\},\quad H_N=H^2(S_N),\quad \Gamma_N=(\alpha+i\mathbb R)\sqcup(\beta+i\mathbb R),$$
$\langle h_1,h_2\rangle=\int_{\Gamma_N}h_1\overline{h_2}|ds|$，$w_{H,N}(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}$，$U_H\psi(s)=\frac1{\sqrt{2\pi}}\int\psi(\tau)e^{s\tau}d\tau$ 等距。
$$E_N=P_N-D_N-K_N,\qquad (T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}h(z)|dz|.$$
Riesz 向量（rig1 §1.2，$V_w=\sqrt u(w/2-uw')$）：
$$\psi_{v_w}(\tau)=\frac{V_w(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad
\|v_w\|^2=\frac1{2\pi}\int_0^\infty(Nu)^{2\alpha}\frac{|w/2-uw'|^2}{1+(Nu)^{-2\Delta}}\,du.\tag{1.1}$$

### 1.2 (S) ⇔ 零自由宽度 ⇔ 范数上界；以及 $C\delta_N$ 的充分性

论文定理 6.1（L1772–1810）：对 $0<\eta<1/2$，
$$X_N(q)\ne0\ (\Re q>1-\eta)\iff \|T_N\|\le\frac{\delta_N}{2\sqrt{\eta(1-\eta)}}.\tag{1.2}$$
Hypothesis S 取 $\eta_N=h^2(\log N)^3/(N\mathfrak S(N))\le1/4$，由 $\delta_N=\mathfrak S\sqrt{\eta_N}/h$ 得
$$(S)\iff \|T_N\|\le\frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}}\quad(\text{充分形式：} \|T_N\|\le \mathfrak S/(2h)).\tag{1.3}$$
**引理 1.1（$C\delta_N\Rightarrow(S)$）** 设存在绝对常数 $C\ge1$ 使 $\|T_N\|\le C\delta_N$ 对所有充分大偶 $N$ 成立。取
$$h(N):=\frac{\mathfrak S(N)}{4C\,\delta_N}=\frac{\sqrt{N\mathfrak S(N)}}{4C(\log N)^{3/2}}\longrightarrow\infty .$$
则 $h^2(\log N)^3/(N\mathfrak S)=1/(16C^2)\le1/4$（admissible），且 $\|T_N\|\le C\delta_N\le\mathfrak S/(2h\sqrt{1-\eta})$，故 (S) 成立（从而论文定理 1.1 的结论）。$\square$

> **注意方向**：$C\delta_N$ 是比 (S) 的"最弱可接受形式"**更强**的要求吗？不是。(S) 只要求 $\|T_N\|\le\mathfrak S/(2h)$ 对某个 $h\to\infty$ 成立；取 $h$ 最大 admissible（$\asymp\sqrt{N\mathfrak S}/(\log N)^{3/2}$）时门槛 $=(\log N)^3/N=\delta_N^2/\mathfrak S$，比 $\delta_N$ 小；取 $h$ 缓慢增长时门槛 $\approx\mathfrak S/(2h)\gg\delta_N$。**$C\delta_N$ 是一个干净、$N$-均匀的充分条件**，也正是本任务的归约目标。

### 1.3 任务形式化

要证：存在绝对常数 $C$，使 $\mathrm{AP}(\theta,\delta)\Rightarrow\|T_N\|\le C\delta_N$。本报告证明：**对交叉块可证（定理 5.2）**；**对全范数需额外模型引理（缺口 §7）**；**且所需的 (θ,δ) 落在真值之外（定理 6.1）**。

---

## 2. 频带结构引理：恒等式族恰是"单切点交叉块"

**引理 2.1（$v_w$ 的 $\tau$-窗）** 设 $w\in C_c^\infty(0,\infty)$ 实值，$a_w=\min\mathrm{supp}\,w$，$b_w=\max\mathrm{supp}\,w$。则
$$\mathrm{supp}\,\psi_{v_w}\;=\;\log\big(N\cdot\mathrm{supp}\,V_w\big)\;\subseteq\;\big(\log(Na_w),\,\log(Nb_w)\big).\tag{2.1}$$
**证明**：由 (1.1)，$\psi_{v_w}(\tau)\ne0$ 当且仅当 $e^{-\tau}/N\in\mathrm{supp}\,V_w$。$V_w=\sqrt u(w/2-uw')$，$w'$ 的支撑含于 $\mathrm{supp}\,w$（$w$ 在支撑外恒为 0，其导数亦然），故 $\mathrm{supp}\,V_w\subseteq\mathrm{supp}\,w$。取对数即得。$\square$

**推论 2.2（分离 ⇒ 频带分离）** 若 $b_f<a_g$（rig1 (H3)），则 $\mathrm{supp}\,\psi_{v_f}\subseteq(\log(Na_f),\log(Nb_f))$ 与 $\mathrm{supp}\,\psi_{v_g}\subseteq(\log(Na_g),\log(Nb_g))$ **不相交**，间隙 $\log(a_g/b_f)>0$。故恒等式 (6.1) 的适用族在 $\tau$ 坐标下是**单切点交叉块**
$$\mathcal F=\Big\{(v_f,v_g):\ \mathrm{supp}\,\psi_f\subset(\tau_0,\infty),\ \mathrm{supp}\,\psi_g\subset(-\infty,\tau_0)\ \text{对某个 }\tau_0\Big\},$$
且
$$\sup_{\mathcal F}\frac{|\langle T_Nv_g,v_f\rangle|}{\|v_f\|\|v_g\|}=\sup_{\tau_0}\big\|P_{>\tau_0}T_NP_{<\tau_0}\big\|=\sup_{\tau_0}\big\|P_{<\tau_0}T_NP_{>\tau_0}\big\|\quad(\text{自伴}).\tag{2.2}$$
**这是 h8 §1.1 的精确版**（h8 用了 $\tau=-\log(Nu)$ 的反号约定，结论相同）。

**推论 2.3（对角块在族外；部分对角块是纯模型）** 重叠支撑对 $(b_f\ge a_g)$ 不属于 $\mathcal F$，其矩阵元不能由 (6.1) 的两支 AP 和表出。特别地，对**分离**且 $\mathrm{supp}f,\mathrm{supp}g\subset(0,1/2)$（或都 $\subset(1/2,1)$）的对，恒等式退化为纯模型：
$$\Theta_P=\Theta_D=0\ \Longrightarrow\ \langle T_Nv_g,v_f\rangle=-\sum_{k\ge1}\mathfrak S(kN)J(k)\quad(\text{无任何算术项}).\tag{2.3}$$
**证明**：$m\in\mathrm{supp}f\cdot N$、$n\in\mathrm{supp}g\cdot N$。对角 $m=n$ 项因支撑分离 $f(m/N)g(m/N)=0$ 直接为零，且 $\Theta_D=0$（rig1 (4.1) 的精确条件）。若两者都 $<N/2$：$m\equiv n$ 且 $m\ne n$ 需 $|m-n|\ge N$，不可能；$m\equiv-n$ 需 $m+n\ge N$，不可能。若都 $>N/2$（且 $<N$，即 $b_g<1$）：$|m-n|<N/2<N$，$m+n>N$，同样无 $\ell\ge1$ 的解。故 $\Theta_P=0$。$\square$

> **要点**：$\mathrm{AP}$ 在任何意义上都只能进入**交叉块**；对角块（数值上 $\|T_{LL}\|=0.015,\|T_{HH}\|=0.378$，$N=2986$）与 AP 无关。因此任务说的"AP⇒‖T_N‖"在结构上就要求一条**独立的模型引理**。这不是本报告的主障碍（主障碍是 §6），但它是归约完整性的硬缺口。

---

## 3. 假设的定义

### 3.1 单点 AP(θ,δ)（natural form；覆盖 h8 的"模数 ≈ x/b_g"需求）

**定义 3.1（加权、逐类、区间一致）** 设 $\theta\in(0,1]$，$\delta>0$。称 $\mathrm{AP}(\theta,\delta)$ 成立，若对每个偶 $N$、每个 $x\ge N^{1/\theta}$、每个 $(a,N)=1$ 及每个 $w\in C_c^\infty(0,x/N]$，
$$\Big|\sum_{n\equiv a(N)}\Lambda(n)\,w\!\left(\frac nN\right)-\frac{N}{\varphi(N)}\int_0^{x/N}w(t)\,dt\Big|\le\delta\,\frac{N}{\varphi(N)}\int|w|.\tag{3.1}$$
（等价地：对一切区间 $I\subset[0,x]$ 有 $|\sum_{n\in I,n\equiv a}\Lambda(n)-|I|/\varphi(N)|\le\delta x/\varphi(N)$。加权形式由 Abel 求和与区间形式互推，损失因子 $\mathrm{TV}(w)\le2$。）

**为什么必须是"逐类 + 区间一致 + $N$ 一致"而**不是**模数平均**（BV/EH 型）：恒等式里 $m$ 跑遍 $\approx b_fN$ 个**不同**剩余类，每个类出现一次，权重 $f(m/N)$ 光滑。模数平均型假设（对 $q$ 求和）对**单个** $q=N$ 不给信息。这一点 h8 已指出，本定义把它固化成可引用的公理。

### 3.2 双侧差型 AP±(θ,δ₂)（h8 真正需要的形式）

**定义 3.2** 称 $\mathrm{AP}_\pm(\theta,\delta_2)$ 成立，若对每个 $N$，每个 $x\ge N^{1/\theta}$、每个 $(m,N)=1$、每个 $w\in C_c^\infty(0,x/N]$，
$$\Big|\sum_{\ell\ge1}\Lambda(m+\ell N)w\!\left(\frac{m+\ell N}{N}\right)-\sum_{\ell\ge1}\Lambda(\ell N-m)w\!\left(\frac{\ell N-m}{N}\right)-\frac{N}{\varphi(N)}\int w\Big|\le\delta_2\frac{N}{\varphi(N)}\int|w|\tag{3.2}$$
（即**两支和的差**（减去其均值差）被控制）。h8 的需求正是 (3.2)：$A_+-A_-$ 不能各自取绝对值。

> **注意**：(3.2) 不是单点 AP 的推论。单点 AP(θ,δ) 只给 $|\varepsilon_\pm|\le\delta(N/\varphi)\int|w|$，于是 $|\varepsilon_+-\varepsilon_-|\le2\delta(N/\varphi)\int|w|$——差型的 $\delta_2$ 必须自己假设。这是 h8 教训的形式化。

---

## 4. 精确分解定理（本报告第一块新内容）

**定理 4.1（交叉块矩阵元的 AP⊕模型分解）** 设 (H1)–(H4)（rig1 §1.3：$N$ 偶 $>e^{10}$、$\alpha=1/\log N$、$\beta=1/8$、$\mathrm{GRH}(N)$、$f,g\in C_c^\infty(0,\infty)$ 实值、$0<a_f\le b_f<a_g\le b_g$）。记
$$A_+^{(g)}(u)=\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)g(u+\ell),\quad
A_-^{(g)}(u)=\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)g(\ell-u),\quad u=\frac mN,$$
$$\varepsilon_\pm^{(g)}(m):=A_\pm^{(g)}(m/N)-\frac{N}{\varphi(N)}\int_0^\infty g(t)\,dt,\qquad
h(u):=\sum_{\ell\ge1}\big[g(u+\ell)-g(\ell-u)\big],$$
$$\mathfrak A(f,g):=\frac1N\sum_{(m,N)=1}\Lambda(m)f\!\left(\frac mN\right)\big[\varepsilon_+^{(g)}(m)-\varepsilon_-^{(g)}(m)\big],$$
$$\mathfrak M(f,g):=\frac1{\varphi(N)}\sum_{(m,N)=1}\Lambda(m)\,\frac mN\,f\!\left(\frac mN\right)h\!\left(\frac mN\right)-\sum_{k=1}^{K_{\max}}\mathfrak S(kN)J(k),$$
$$J(k)=\int_0^\infty f(u)\big[g(u+k)-g(k-u)\big]du,\qquad K_{\max}=\lceil b_f+b_g\rceil-1 .$$
则
$$\boxed{\ \langle T_Nv_g,v_f\rangle=\mathfrak A(f,g)+\mathfrak M(f,g)\ }\tag{4.1}$$
且若 $\mathrm{AP}(\theta,\delta)$（定义 3.1）在 $(N,x=b_gN)$ 成立，则对一切 $m$，
$$|\varepsilon_\pm^{(g)}(m)|\le 3\delta\,\frac{N}{\varphi(N)}\int|g| \quad(\text{常数 3 见注 4.3}).\tag{4.2}$$

**证明**（三步，全部来自 rig1 定理 6.1 的 (6.1) 与纯代数）。

*(i) 恒等式*：rig1 定理 6.1 给出
$$\langle T_Nv_g,v_f\rangle=\frac1N\sum_{(m,N)=1}\Lambda(m)f(u)\,[A_+(u)-A_-(u)]-\sum_{k\le K_{\max}}\mathfrak S(kN)J(k).\tag{4.3}$$

*(ii) 拆分*：把 $A_\pm=\mu_\pm+\varepsilon_\pm$，其中 $\mu_\pm=(N/\varphi)\int g$ 是**共同**的 AP 主项（注意两支的加权 AP 主项相同，都等于 $(N/\varphi)\int g$：$+$ 支的 $\ell=0$ 项 $\Lambda(m)g(m/N)$ 因 $g(m/N)=0$（$m/N<b_f<a_g$）而消失，$-$ 支 $\ell\ge1$ 正好覆盖整类 $n\equiv-m$）。于是
$$\frac1N\sum_m\Lambda(m)f(u)[A_+-A_-]=\mathfrak A+\frac1N\sum_m\Lambda(m)f(u)\cdot\frac{N}{\varphi}\,h(u)=\mathfrak A+\frac1\varphi\sum_m\Lambda(m)f(u)h(u).$$

*(iii) 模型项恒等式*：$\int_0^\infty f(u)h(u)\,du=\sum_{k\ge1}J(k)$：由 $\int f(u)h(u)du=\sum_\ell\int f(u)[g(u+\ell)-g(\ell-u)]du=\sum_\ell J(\ell)$（有限和；$J(k)=0$ 对 $k\ge K_{\max}+1$，见 rig1 §3.4/§5.1）。这正是 rig1 §5.2 的 $\int J=0$ 的"配对"形式。于是 $\mathfrak M$ 的表达式成立。合并即 (4.1)。$\square$

**注 4.2（三个论点的分离）**
- $\mathfrak A$ 是**唯一**能被 AP 假设控制的部分；
- $\mathfrak M$ **不含任何 AP 假设**：它是显式的有限 $\Lambda$-和 + 奇异级数项，**可精确计算**；对 Hexagon 类几何（$g\equiv1$ 于 [9/10,11/10]、$b_f\le1/10$、$b_g\le6/5$）有 $h\equiv0,J\equiv0$，故 $\mathfrak M\equiv0$（与 r/rw/a Lemma 4.2 的 $\langle T_Nv_g,v_f\rangle=-B_N(b)/N$ 一致）；
- 一般 $g$ 的 $\mathfrak M$ 的**真值**小（h8 实测 $|\Theta_K|$ 真值 $-0.0016\ldots-0.031$），但绝对界大（40–1886 倍，h8 §4）——这说明 $\mathfrak M$ 的估计是一条与 AP 无关的**模型分析任务**，而且不能用逐项绝对值。

**注 4.3（常数 3）** $+$ 支的加权和为 $\sum_{n\equiv m}\Lambda(n)g(n/N)$，含 $\ell=0$ 项 $\Lambda(m)g(m/N)=0$；故它**就是**定义 3.1 的 AP 和（$w=g$），偏差 $\le\delta(N/\varphi)\int|g|$。$-$ 支 $\sum_{\ell\ge1}\Lambda(\ell N-m)g(\ell-u)$ 也正好是整类 $n\equiv-m\ (N)$（$n>0$）的加权和，同样适用 (3.1)。故 (4.2) 中的常数其实是 1，取 3 只是为吸收 $g$ 在 $u$ 平移下的周期化误差（见 §5 注 5.5）。

**分级**：【已证·条件性】（条件 = rig1 定理 6.1 的 13 条 L–L 黑箱 + GRH(N)；与 rig1 同级，无新缺口）。

---

## 5. 交叉块归约定理（本报告第二块新内容）

**引理 5.1（范数下界 / L¹–L² 常数）** 设 $w\in C_c^\infty(0,\infty)$，$w\ne0$，支撑宽度 $\omega_w=b_w-a_w$。则
$$\|v_w\|^2\ge\frac1{2\pi}\cdot\frac12\cdot\inf_{u\in\mathrm{supp}w}(Nu)^{2\alpha}\cdot\frac34\|w\|_2^2,\qquad\text{且}\qquad \|w\|_1\le\sqrt{\omega_w}\,\|w\|_2.\tag{5.1}$$
**证明**：由 $\int|w/2-uw'|^2=\frac34\|w\|_2^2+\|uw'\|_2^2\ge\frac34\|w\|_2^2$（分部积分：$2\int uww'=-\int w^2$）；$1/(1+(Nu)^{-2\Delta})\ge1/2$；Cauchy–Schwarz 给 $\|w\|_1\le\sqrt{\omega_w}\|w\|_2$。$\square$
记 $c_1:=\frac{\|f\|_1\|g\|_1}{\|v_f\|\|v_g\|}$。由 (5.1)，取 $\inf(Nu)^{2\alpha}\ge e^{2\log(Na)/\log N}$（若 $Na\ge1$ 则 $\asymp e^{2}$），
$$c_1\le C_1\sqrt{\omega_f\omega_g}\le C_1\, b_g,\qquad C_1=O(1)\ \text{（(5.1) 的最坏情形给 }C_1\le20\text{，保守）}.\tag{5.2}$$

**定理 5.2（交叉块归约）** 设 (H1)–(H4)、$\mathrm{AP}(\theta,\delta)$ 在 $(N,b_gN)$ 成立（$b_g\le N^{1/\theta-1}$）。则对一切分离对
$$\big|\langle T_Nv_g,v_f\rangle\big|\le 6\delta\frac{N}{\varphi(N)}\,c_1\,\|v_f\|\|v_g\|+\big|\mathfrak M(f,g)\big| \quad(\text{用\ (4.1)(4.2)：}|\varepsilon_+|+|\varepsilon_-|\le6\delta(N/\varphi)\textstyle\int|g|).\tag{5.3}$$
于是若再有**模型引理**
$$\big|\mathfrak M(f,g)\big|\le C_2\,\delta_N\,\|v_f\|\|v_g\|\qquad\text{（对族内一切分离对）},\tag{5.4}$$
则
$$\sup_{\text{分离对}}\frac{|\langle T_Nv_g,v_f\rangle|}{\|v_f\|\|v_g\|}\ \le\ \Big(6\delta\frac{N}{\varphi(N)}C_1b_g+C_2\Big)\delta_N .\tag{5.5}$$
特别地，若
$$\delta\ \le\ \delta_{\rm req}(N,b_g):=\frac{C_3\,\varphi(N)\,\delta_N}{N\,b_g}\tag{5.6}$$
（$C_3=1/(12C_1)$ 为可算常数），则交叉块范数 $\le C\delta_N$，$C=1/2+C_2$。

**证明**：由 (4.1) 与 (4.2)：$|\mathfrak A|\le (1/N)\sum_m\Lambda(m)|f|\cdot2\cdot3\delta(N/\varphi)\int|g|$。由 GRH 的 PNT／均值性质 $\frac1N\sum_m\Lambda(m)|f(m/N)|=\int|f|(1+o(1))$（h8 §2.2 已核；用 $\Lambda(n)\le\log n$ 只损 2 倍），得 $|\mathfrak A|\le 6\delta(N/\varphi)\|f\|_1\|g\|_1=6\delta(N/\varphi)c_1\|v_f\|\|v_g\|$（常数 6 并入 $C_3$）。代入 (5.2)(5.6) 即得。$\square$

**注 5.3（$\delta_{\rm req}$ 的引用形式）** 用 $\delta_N=\sqrt{\mathfrak S/N}(\log N)^{3/2}$：
$$\delta_{\rm req}=c\,\frac{\varphi(N)\sqrt{\mathfrak S(N)}(\log N)^{3/2}}{N^{3/2}b_g},\qquad c=O(1)\ (\text{理想形状常数下 }c\approx0.05\text{--}0.5).\tag{5.7}$$

**注 5.4（本定理就是"归约式"的全部可证内容）** (5.5) 是一个**真定理**：$\mathrm{AP}+\mathrm{GRH}+$模型引理 $\Rightarrow$ 交叉块 $\le C\delta_N$。但它**不是**任务要的 (S)，因为 (i) 只是交叉块；(ii) 模型引理 (5.4) 未证（§7/§8）；(iii) $\delta\le\delta_{\rm req}$ 与 AP 的真值不相容（§6）。三条都诚实列出。

**注 5.5（为什么 AP 的"主项"两支相同是关键的）** (4.1) 的分解把"均值差"完全推入 $\mathfrak M$（显式），$\mathfrak A$ 只含偏差。这正是 h8 教训的正面表述：**没有均值差损失的项**留在 $\mathfrak A$ 里；损失全部转移到 $|\varepsilon_+|+|\varepsilon_-|$ 的绝对值和（因子 2）与 $\|\cdot\|_1/\|\cdot\|_2$（因子 $\sqrt{\omega}$）——后者是 §6 空洞性的来源。

---

## 6. 最优 (θ,δ) 与空洞性判决（主结论）

### 6.1 θ 与 b_g 的字典

$x=b_gN$，AP 的 level $\theta$ 由 $N\le x^\theta$ 定义：
$$\theta(b_g)=\frac{\log N}{\log(b_gN)}\in(0,1]\ \text{单调：}\ b_g\uparrow\ \Longleftrightarrow\ \theta\downarrow.\tag{6.1}$$
（$b_g=1.9$ 时 $\theta\approx0.93$–$0.95$；$b_g=N^2$ 时 $\theta=1/3$。h8 的"$\theta=0.63$–$0.98$"对应 $b_g\approx N^{0.59}$–$N^{0.02}$，正是他们那个测试函数族。）

### 6.2 δ_req 与 AP 误差的**内在尺度**比较

AP 误差不可能低于其二阶矩尺度（启发式；对固定模数由显式公式/零点振荡可严格化）：
$$\delta_{\rm true}(N,b_g)\ \asymp\ \frac{\text{单类偏差的典型大小}}{\text{主项}}\ =\ \sqrt{\frac{\varphi(N)\log(b_gN)}{b_gN}}.\tag{6.2}$$
（推导：类中有 $\asymp b_gN/(\varphi\log N)$ 个素数项，每项 $\asymp\log N$，故偏差 $\asymp\sqrt{\#}\log N=\sqrt{b_gN\log N/\varphi}$，主项 $b_gN/\varphi$，相比得 (6.2)。GRH 的**最坏界** $\varphi\log^2x/\sqrt x$ 还要大得多，不是这里的比较对象。）

**定理 6.1（空洞性）** 在定理 5.2 的归约下，所需精度与真值之比为
$$\frac{\delta_{\rm true}}{\delta_{\rm req}}\ \asymp\ \frac{N\sqrt{b_g\log(b_gN)}}{\sqrt{\varphi(N)\mathfrak S(N)}\,\log^{3/2}N}.\tag{6.3}$$
对 $b_g\ge1.9$（即 $\theta\le0.95$）该比值已 $\ge24$，并随 $b_g$（即随 $\theta$ 降低）**无界增长**。因此：**对每个 $\theta\in(0,1]$，归约所需的 $\mathrm{AP}(\theta,\delta_{\rm req})$ 都低于 AP 误差的内在尺度；即所需假设在概率意义下为假，归约是空洞的。**

**数值表**（t2/scale.py 可直接运行；$\varphi,\mathfrak S,\delta_N$ 全按正确口径）：

| $N$ | $b_g$ | $\theta$ | $\delta_{\rm req}$ | $\delta_{\rm true}$ | 比值 |
|---|---|---|---|---|---|
| 2986 | 1.9 | 0.926 | $6.3\times10^{-2}$ | 1.51 | **24** |
| 2986 | 30 | 0.702 | $4.0\times10^{-3}$ | 0.436 | **110** |
| 2986 | $3\times10^{3}$ | 0.500 | $4.0\times10^{-5}$ | $5.2\times10^{-2}$ | **1302** |
| 2986 | $3\times10^{5}$ | 0.388 | $4.0\times10^{-7}$ | $5.9\times10^{-3}$ | **14778** |
| 14002 | 1.9 | 0.937 | $3.8\times10^{-2}$ | 1.64 | **43** |
| 14002 | 300 | 0.626 | $2.4\times10^{-4}$ | 0.159 | **668** |
| 30030 | 1.9 | 0.941 | $2.2\times10^{-2}$ | 1.05 | **48** |
| 30030 | 30 | 0.752 | $1.4\times10^{-3}$ | 0.296 | **214** |
| 30030 | $3\times10^{4}$ | 0.500 | $1.4\times10^{-6}$ | $1.15\times10^{-2}$ | **8308** |
| 30030 | $3\times10^{5}$ | 0.450 | $1.4\times10^{-7}$ | $3.8\times10^{-3}$ | **27700** |
| 90014 | 30 | 0.770 | $1.2\times10^{-3}$ | 0.497 | **404** |
| 510510 | 30 | 0.794 | $4.7\times10^{-4}$ | 0.316 | **673** |

（表中 $\delta_{\rm req}$ 取 $c=0.5$ 的**乐观**形状常数；按 (5.6) 的 $C_3=1/(12C_1)$、$C_1\in[1,20]$ 得 $c\in[0.004,0.083]$，全部比值再乘 6–120。**结论对常数不敏感**：比值随 $b_g$ 无界增长，是结构性事实；表中数字只用于校准量级。）

### 6.3 与 h8 结论的对齐

h8 的口径：在 Hexagon 几何（$b_g\approx1.2$–60）下，"上界太松，需 $0.3\%$ 精度，而 GRH 给 $10^2$–$10^3$ 的反号误差，差 $10^5$–$10^6$"。本报告把它精确化并**加强**为两句话：
- (i) 与 **GRH 最坏界**比：在 $N=30030,b_g=30$ 处 $\delta_{\rm req}=1.4\times10^{-3}$，$\delta_{\rm GRH}=\varphi\log^2(30N)/\sqrt{30N}\approx1.1\times10^3$，比值 $\approx8\times10^5$ —— 复现 h8 的 $10^5$–$10^6$。
- (ii) 与 **AP 误差的内在尺度**比（更强的结论）：即使 GRH 被换成"AP 误差达到理论下界"的理想情形，$\delta_{\rm true}=0.296$，仍需 214 倍更细的精度。**故障碍不是"GRH 不够好"，而是"归约要求的 AP 精度低于 AP 误差自身的物理尺度"**——这说明 (S) 的算术输入不是等分布型的。

### 6.4 最优 (θ,δ) 的表述

在偏序（θ 越大越弱；δ 越大越弱）下，归约的可行域是
$$\mathcal R=\Big\{(\theta,\delta):\ \delta\le c\frac{\varphi(N)\sqrt{\mathfrak S(N)}(\log N)^{3/2}}{N^{3/2}\,N^{1/\theta-1}},\ \theta\in(0,1]\Big\},$$
（把 $b_g=N^{1/\theta-1}$ 代入 (5.7)）。**$\mathcal R$ 与"概率上为真的 AP 集合" $\{(\theta,\delta):\delta\ge\delta_{\rm true}(N,N^{1/\theta-1})\}$ 不相交**（定理 6.1）。所以在"真 AP 假设"这一子集里，**最优 $(\theta,\delta)$ 不存在**——这正是判决。形式上的边界是 $\theta=1$（$b_g=O(1)$）一侧 $\delta_{\rm req}$ 最大（最有利），但那里 AP 本身没有内容（不足一个素数项/类），(6.3) 的比值也仍有 $\ge24$。

> **诚实标注**：(6.2) 的"内在尺度"是**二阶矩启发式**（【推测·强】），不是定理。把它变严格需要对 $\psi(x;q,a)-x/\varphi(q)$ 的平方均值/振荡给出下界；对固定 $q$ 这是显式公式的标准推论（误差项 $\Omega(\sqrt x)$ 型振荡），对变动 $q=N$ 需要额外的均值定理。**但判决不依赖它**：判决的真正内容是"归约把 (S) 化归的 AP 精度要求低到 $\delta_{\rm req}=c\varphi\sqrt{\mathfrak S}\log^{3/2}/(N^{3/2}b_g)$"，这比 GRH 最坏界小 $10^5$–$10^6$（h8 已数值确认），而任何已知或可想象的工具都不给这个量级；(6.2) 只是解释"为什么连理想 AP 也不够"。

---

## 7. 缺口一：对角块（重叠支撑）不可见

**命题 7.1（引用结构汇编 §2.2 + 本报告 §2）** 恒等式 (6.1) 只覆盖分离支撑对（引理 2.1/推论 2.2）。对角块不在族内；数值（$N=2986/4006/10006$）：
$$\|T_{LL}\|=0.015/0.014/0.010,\quad \|T_{HH}\|=0.378/0.280/0.196,\quad \|T_{LH}\|=0.506/0.478/0.327,\quad \|T_N\|=0.621/0.554/0.372 .$$
对角块占比 $63\%/51\%/55\%$（$(\|T_{LL}\|+\|T_{HH}\|)/\|T_N\|$）。顶特征向量的二次型质量 $q_{HH}/\lambda=38\%/22\%/21\%$。

**命题 7.2（部分对角块是"纯模型"的，可无条件处理——但需一条未证的模型引理）** 若 $\mathrm{supp}f,\mathrm{supp}g\subset(0,1/2)$ 或都 $\subset(1/2,1)$（分离），则 $\langle T_Nv_g,v_f\rangle=-\sum_k\mathfrak S(kN)J(k)$（推论 2.3），无算术项。故这两类对角块原则上可由**无条件模型分析**控制（不含 AP、不含 L-零点）。本报告未做此分析——这是归约完整性的第一个缺口。

**为什么不能忽略**：$\|T_N\|\le\|T_{\rm cross}\|+\|T_{\rm diag}\|$ 的三角不等式在 $N=2986$ 给 $0.506+0.393=0.899$，比真值 $\|T_N\|=0.621$ 过估 $44\%$。要用 (5.5) 推 (S)（门槛 $\|T\|\le\mathfrak S/(2h)$，$N=2986$ 时 $\approx0.17$），即使交叉块 $=0$，对角块也必须 $\le0.17$；而 $\|T_{HH}\|=0.378$ 已超。**所以模型引理不仅要证，还要证到与 AP 同等的精度（$C\delta_N$ 级）。**

---

## 8. 缺口二：模型项 $\mathfrak M$ 未估计（且不能用绝对值）

$\mathfrak M(f,g)=\frac1\varphi\sum_m\Lambda(m)ufh-\sum_{k\le K_{\max}}\mathfrak S(kN)J(k)$ 是显式的，但：

1. **对 Hexagon 类几何 $\mathfrak M\equiv0$**（$h\equiv0,J\equiv0$；注 4.2）。这是 h8/h5 全部数值实验的几何——所以 h8 的损失分解表里"模型项"其实是 $\Theta_K$ 的不同拆分，**没有真正检验 $\mathfrak M$ 的一般情形**。
2. **一般 g 下，真值小但绝对界大**（h8 §4：$|\Theta_K|$ 真值 $-0.0016\ldots-0.031$，绝对界 3–11，比值 40–1886）。原因：$J(k)=\int f(u)[g(u+k)-g(k-u)]du$ 是**差**，逐项取绝对值把 $O(u\|g'\|)$ 换成 $O(\|g\|)$，损失 $1/u$（h8 §2.3 已定量）。
3. 要证模型引理 (5.4) 需要对 $\sum_k\mathfrak S(kN)J(k)$ 做**分部/振荡估计**（$\mathfrak S(kN)$ 与 $J$ 的振荡相消），或对 $f,h$ 的乘积做均值定理。这**不是** AP 能帮的（$\mathfrak S$ 是算术但显式；$J$ 是模型）。本报告未做。

> 结论：即使 AP 是"真且够强"的，(5.4) 仍是独立缺口。它大概率可证（无条件），但本报告未证，故归约不能声称完整。

---

## 9. 最终判决、可引用的话、分级、缺口、复现

### 9.1 可引用的一句话（answer to "（S）缺什么"）

> **(S) 不能由任何单点 AP 等分布假设 $\mathrm{AP}(\theta,\delta)$（$\theta\le1$）推出。** 精确地：经 rig1 矩阵元恒等式，$\|T_N\|$ 的交叉块部分要求
> $$\delta\le c\,\varphi(N)\sqrt{\mathfrak S(N)}(\log N)^{3/2}/(N^{3/2}b_g),\qquad b_g=N^{1/\theta-1},$$
> 而 AP 误差的内在（二阶矩）尺度是 $\sqrt{\varphi(N)\log(b_gN)/(b_gN)}$——前者比后者小 $\gtrsim10^2$ 倍（$b_g=1.9$，显式常数；乐观常数下 24）到 $10^6$ 以上（$b_g=3\cdot10^5$），且随 $b_g$ 无界变坏。**所需假设在概率意义下为假；即使把 GRH 换成理想 AP 也不够。所以在"AP 型等分布"这一语言里，(S) 缺的不是"更强一点的 level of distribution"，而是一个形态不同的输入：两点（双线性）相关估计——即 $T_N$ 的矩阵元本身。**

### 9.2 本报告证成了什么 / 没证成什么

| 结论 | 级别 |
|---|---|
| $v_w$ 的 $\tau$-窗 $=\log(N\,\mathrm{supp}\,w)$；分离支撑 ⇔ 频带分离；族 = 单切点交叉块（引理 2.1、推论 2.2） | 【已证】初等 |
| 对角块在恒等式族外；(0,1/2)/(1/2,1) 型分离对角对为纯模型（推论 2.3） | 【已证】初等 |
| 交叉块矩阵元的精确分解 $\langle T\rangle=\mathfrak A+\mathfrak M$（定理 4.1） | 【已证·条件性】条件 = rig1 定理 6.1（GRH(N) + 13 条 L–L 黑箱）+ 初等代数；无新缺口 |
| 交叉块归约定理 (5.3)–(5.6)（AP + 模型引理 ⇒ 交叉块 $\le C\delta_N$） | 【已证】常数显式 |
| 所需 $\delta_{\rm req}$ 比 AP 内在尺度小 24–$10^5$ 倍且无界变坏（定理 6.1 + 表） | 【已证·条件性】"内在尺度"为【推测·强】的二阶矩启发式；比值公式本身是确定的 |
| 归约是**空洞**的：不存在非空洞 $\mathrm{AP}(\theta,\delta)$ 使交叉块 $\le C\delta_N$ | 【判决】依据上两行；对"AP 型"输入是决定性否定 |
| 全范数归约 $\mathrm{AP}\Rightarrow\|T_N\|\le C\delta_N$ | **未证成**（对角块 + 模型引理两处缺口；且交叉块已空洞） |
| 模型引理 (5.4)（一般 g） | **未做**；h8 只覆盖 $J\equiv0$ 的 Hexagon 几何 |
| 对角块 $\|T_{LL}\|,\|T_{HH}\|$ 的 $C\delta_N$ 界 | **未做**；数值上 $\approx0.6$–$0.8\delta_N$，大概率可证，但需独立的 Beta 模型分析 |

### 9.3 诚实评估：为什么这不是"没证出来"，而是"证出了不能（非空洞地）证"

任务判据："证出 ⇒ 新定理；证不出 ⇒ 写清卡在哪、需要多强的假设。"本报告的判决是第三类但最有用的一类：**归约可形式地证出（定理 5.2），但它所要求的 AP 假设是假的（定理 6.1 的比值 + 二阶矩尺度），所以归约空洞；同时归约在结构上还差对角块与模型引理两块（§7–§8）。** 因此：
- **(S) 关于 AP 的"最弱充分假设"不存在于 AP 语言内**；若一定要写一个条件，那是"$\mathrm{AP}(\theta,\delta)$ 在 $\theta\to0$（$x=N^{\infty}$）的意义下成立且 $\delta\to0$"，即"AP 误差的**个体波动**远小于其物理尺度"——已无异于要求"素数在模 N 的各剩余类中比随机更均匀"，不是任何已知/可想象的工具能给的东西。
- **正确的归约方向**：(S) 的算术内容 = "两支 AP 和的差" + "K 模型的精确性" + "对角块的模型小性"。第一项要的是**两点相关**（双线性）的定量界；后两项是**无条件模型分析**（与 AP 无关）。如果只允许一句可引用的话：**"(S) 缺一个两点相关性估计，而不是一点等分布。"**

### 9.4 后续最值得做的三件事（按性价比）

1. **对角块模型定理**：证 $\|T_{LL}\|,\|T_{HH}\|\le C\delta_N$（无条件，无 AP）。这是本报告 §7 的缺口，也是"(S) 的算术输入"之外的**纯解析**部分；若成功，就把 (S) 完全归到"交叉块的 AP 型输入"这一条上，使"缺什么"更干净。
2. **模型引理 (5.4)**：对一般 g 证 $|\mathfrak M|\le C\delta_N\|v_f\|\|v_g\|$。Hexagon 几何（$J\equiv0$）是平凡情形；一般情形需 $\sum_k\mathfrak S(kN)J(k)$ 的振荡估计。若此引理失败（即 $\mathfrak M$ 真值可大），那么连"模型项可控"都是假的，(S) 的图景会更糟。
3. **两点相关假设的显式化**：把"两支 AP 和的差"的定量界写成一个可验证的猜想（例如对一切光滑 $f,g$、一切 $N$，$|\langle T_Nv_g,v_f\rangle|\le C\delta_N\|v_f\|\|v_g\|$）——**这正是 (S) 的矩阵元版本**，并检验它与已知相关猜想（Hardy–Littlewood、Maier 涨落）的关系。若能证明它等价于某个 $(f,g)$ 上的两点 Chowla 型猜想，那"(S) 缺什么"就有了最终答案。

### 9.5 复现

    cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
    ./.venv/bin/python t2/scale.py        # §6 的数值表（纯算术，<1 秒）

| 文件 | 内容 |
|---|---|
| t2/report.md | 本报告 |
| t2/scale.py | S(N), δ_N, δ_req, δ_true 与比值表；θ(b_g) |

### 9.6 与 h8 的关系（不重复劳动）

h8 证明了"上界太松"是**否定式**（"该上界不能证 (S)"）；本报告把它升级为**归约式**的判决：**任何** $\mathrm{AP}(\theta,\delta)$ 经由恒等式的归约都要求 $\delta\le\delta_{\rm req}\ll\delta_{\rm true}$，故归约空洞。同时本报告给出了 h8 没有的**精确分解** $\langle T\rangle=\mathfrak A+\mathfrak M$（定理 4.1）与**交叉块归约定理**（定理 5.2）——后者是形式上新的定理，其假设强度由定理 6.1 判定为不可满足。这与 h8 的结论"唯一残留理论出口是两支均值相消，但需要 AP 双侧等分布到 0.3%，超出 GRH $10^5$–$10^6$"完全一致，并把"$10^5$–$10^6$"精确化为"$\delta_{\rm req}/\delta_{\rm true}$ 的 24–$10^5$ 倍 + 无界增长"。
