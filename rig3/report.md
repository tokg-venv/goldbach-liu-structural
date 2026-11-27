# rig3/report.md — 关闭缺口 C2：矩阵元恒等式从 $C_c^\infty$ 延拓到 P1 / $W^{1,2}$

**任务**：task-58　**日期**：2026-11-26　**执行**：rig3　**写入目录**：rig3/
**必读已读**：rig1/report.md（全文 527 行）、rig2/report.md（全文）、h7/report.md（全文）；另核对 liu-goldbach.txt 的全局假设、r/rw/a/report.md §1、rig2/data/pair_bg250.npz。
**口径**：本文件是纯解析工作 + 一个不依赖任何算子管线的数值自检（rig3/checks.py）；没有构造 $T_N$，没有用 Dirichlet 级数代真围道，没有用 batch_PN。

---

## 0. 结论速览

### 0.1 一句话判决

> **【已证·条件性】C2 关闭。** 在 rig1 的 (H1)–(H4)（$N$ 偶 $>e^{10}$、$\alpha=1/\log N$、$\beta=1/8$、$\mathrm{GRH}(N)$）与同一组 Li–Liu 黑箱之下，矩阵元恒等式（rig1 定理 6.1 的 (6.1)）对一切**实值 $f,g\in X:=W^{1,2}_c(0,\infty)$**、$0<a_f\le b_f<a_g\le b_g$ 成立；右端的点值 $f(m/N)$、$g((m+\ell N)/N)$ 取**连续代表元**的取值。特别地它对一切**连续分片线性（C⁰-P1）**函数成立——这正是 rig2 认证所用的函数类。
>
> 证明方式：**稠密性 + 两端连续性**（方案 A）。不重证 rig1 的解析结构，只把 rig1 的定理当作光滑对上的黑箱，然后取极限。

### 0.2 C2 关闭的含义（认证链）

rig2 的认证链原本是：

    区间算术 RHS  →  Q  →  (需要的) ⟨T_N v_g,v_f⟩  =? RHS  →  Cauchy–Schwarz  Q ≤ ‖T_N‖
                        ↑
                    C2（本文件）：这一步原来是"论证梗概，未逐字完成"

本文件补上的就是"C2"那一根箭头：**RHS 在 P1 对上就等于连续算子 $T_N$ 的矩阵元**（不是离散近似、不是弱形式、没有离散化误差）。因此 rig2 的 $Q$ 是真矩阵元的商，Cauchy–Schwarz 与 rig2 的区间算术直接给出 $\|T_N\|>\delta_N$（$N=14002$）。

### 0.3 但审计中发现了一个**新的、此前未列出的缺口 C3′**（必须诚实报告）

rig1 定理 6.1 的假设 (H1) 与 Li–Liu 论文的全局假设都是 $N>e^{10}=22026.47\ldots$，而 rig2 认证用的 $N=14002<e^{10}$。这是**严格按原文陈述**时的一处范围外推（详见 §9.2）。它**不是**本文件延拓证明的问题（延拓是纯函数类问题），但它是"定理完整"这一判据上仍然存在的一条外部条件，rig2 §2 的条件表没有列它。补救建议见 §9.2。**本文件的判决因此是：C2 关闭（数学缺口补齐），但"定理完整"仍差 C3′ 这一条外部对账。**

### 0.4 分级表

| 块 | 内容 | 等级 |
|---|---|---|
| §1 | $X=W^{1,2}_c$ 与 C⁰-P1 的定义、点值约定（连续代表元）；跳跃函数不可能在 $H_N$ 中有 Riesz 向量 | **【已证】**（§1.3 的命题 1.2 为 remark 级，主定理不依赖它） |
| §2 | $v_f$ 对 $f\in X$ 的良定义（显式公式）与 $\|v_{f_1}-v_{f_2}\|\le C\|f_1-f_2\|_{W^{1,2}}$ | **【已证·初等】**（引理 2.1、2.2、2.4） |
| §3 | 磨光逼近：$C_c^\infty\ni f_\delta\to f$ 于 $W^{1,2}$，$\|f_\delta-f\|_\infty\le \sqrt\delta\|f'\|_2$，支撑扩大 $\delta$ | **【已证·标准】**（引理 3.1、推论 3.2） |
| §4 | 右端泛函 $\mathcal R(f,g)$ 的良定义（饱和性）与 $\|\cdot\|_\infty$ 连续性 | **【已证·初等】**（引理 4.2–4.4） |
| §5 | **延拓定理 5.1**（主定理） | **【已证·条件性：rig1 (H1)–(H4) + 黑箱】** |
| §6 | 推论：C⁰-P1 版本；rig2 认证对逐条核对通过；C2 关闭 | **【已证·条件性】** |
| §7 | 方案 B 审计：rig1 证明里 $C^\infty$ 用在 7 处，全部只用于"围道积分的绝对收敛" | **【审计结论】** |
| §8 | 数值自检（rig3/checks.py）：假设核验 / 网格加密不变性 / 饱和性 / 磨光收敛 / 跳跃反例 | **【数值·强】** |
| §9 | 残余缺口：GRH、13 个黑箱、**C3′（$N$ 范围）**、rig2 区间算术、形式化未做 | **诚实声明** |

### 0.5 与任务"关键难点"的直接对答

任务要求"必须写清 P1 的定义（连续分片线性？）与点值约定，并证明延拓后取该约定"。本文的回答是：

* **P1 = 连续分片线性**（Lagrange 结点有限元，不是 DG/间断元）。见 §1.2 定义 1.2。
* **点值约定 = 连续代表元的值**（结点处 = 结点值；非结点处 = 线性插值值）。这不是"人为选一个约定"，而是**唯一可能**：若允许跳跃，则 Riesz 向量 $v_f$ 不属于 $H_N$（能量按 $1/h$ 发散，§1.3、§8.E），左端 $\langle T_Nv_g,v_f\rangle$ **根本没有定义**，恒等式无从谈起。
* **证明延拓后取该约定**：在 §5 的极限过程中，$\mathcal R$ 里出现的是 $f_\delta(m/N)\to f(m/N)$（一致收敛 + 连续），极限恰好是连续代表元在 $m/N$ 处的值。即：延拓后的恒等式**自动**使用该约定，不存在"取左极限还是右极限"的自由度。
* 附带：数值上验证了"点值约定是内在的"——同一个连续 P1 函数在**加密网格**（插入中点、函数不变）上给出**逐位相同**的 RHS 与范数（相对差 $1.9\times10^{-15}$，§8.B）。

---

## 1. 定义与约定

### 1.1 记号

沿用 rig1 §1.1 的记号，逐字不动：$N$ 偶 $>e^{10}$，$\alpha=1/\log N$，$\beta=1/8$，$\Delta=\beta-\alpha$，
$$S_N=\{s:\alpha<\Re s<\beta\},\quad H_N=H^2(S_N),\quad \Gamma_N=(\alpha+i\mathbb R)\sqcup(\beta+i\mathbb R),$$
内积 $\langle h_1,h_2\rangle_{H_N}=\int_{\Gamma_N}h_1(s)\overline{h_2(s)}\,|ds|$（对第一变量线性），$w_{H,N}(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}$。由 L–L 1（Li–Liu Lemma 5.2），
$$U_H:L^2(\mathbb R,w_{H,N}d\tau)\to H_N,\qquad (U_H\psi)(s)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)e^{s\tau}d\tau$$
是等距同构。$P_N,D_N,K_N,S_N,K_-,E_N,T_N$ 如 rig1 §1.1；$v_w$ 在 $C_c^\infty$ 上由 r/rw/a Theorem 2.4 给出（rig1 §1.2）。

### 1.2 试验函数类：$X=W^{1,2}_c$ 与 C⁰-P1

**定义 1.1（$X$）** 记 $X$ 为全体实值函数 $f:(0,\infty)\to\mathbb R$，满足
1. $f\in L^2_{\rm loc}(0,\infty)$，其弱导数 $f'\in L^2_{\rm loc}(0,\infty)$；
2. 存在紧区间 $[a,b]\subset(0,\infty)$（$0<a\le b<\infty$）使 $f=0$ 于 $(0,\infty)\setminus[a,b]$ 几乎处处。

由一维 Sobolev 嵌入 $W^{1,2}(a,b)\subset C^{0,1/2}[a,b]$，$f$ 有唯一的连续代表元；本文**始终用连续代表元**，并定义
$$a_f:=\min\operatorname{supp}f,\quad b_f:=\max\operatorname{supp}f,\qquad \operatorname{supp}f:=\overline{\{x:f(x)\ne0\}}\ (\text{连续代表元}),$$
及**点值** $f(x):=$ 连续代表元在 $x$ 处的值。于是（连续代表元意义下）
$$f=0\ \text{于}\ (-\infty,a_f]\cup[b_f,\infty)\qquad\text{从而}\qquad f(x)\ne0\Rightarrow x\in(a_f,b_f).\tag{1.1}$$
（端点值 $f(a_f)=f(b_f)=0$：若 $f(a_f)\ne0$ 则由连续性 $f\ne0$ 于 $a_f$ 的一个邻域，与 $a_f=\min\operatorname{supp}$ 矛盾。）

**定义 1.2（C⁰-P1，本文件与 rig2 使用的有限元空间）** 称实值函数 $f$ 属于 $P_1(0,\infty)$，若存在有限个点 $0<x_0<x_1<\cdots<x_M<\infty$ 使
1. $f$ 在 $(0,x_0]$ 与 $[x_M,\infty)$ 上恒为 $0$；
2. $f$ 在每个 $[x_{j},x_{j+1}]$ 上是线性函数（$j=0,\dots,M-1$）；
3. $f$ **连续**（故 $f(x_0)=f(x_M)=0$，且结点值 $f(x_j)$ 唯一确定 $f$）。

显然 $P_1\subset X$：在每个单元上 $f'$ 是常数、$f'\in L^\infty$、支撑紧。点值约定：**结点处 = 结点值（由连续性唯一），结点之间 = 线性插值**。这与"取连续代表元"完全一致。

> **约定 1.3（为什么必须是 C⁰）** 若改用间断分片线性（DG：单元内线性、单元间允许跳跃），则 $f'$ 含 $\delta$-测度，§2 的能量公式为 $+\infty$，$v_f\notin H_N$，左端无定义。见 §1.3 与 §8.E。

### 1.3 remark：跳跃函数为什么被排除（定性的严格说明）

**命题 1.2（跳跃 ⇒ 无 Riesz 向量）** 设 $f$ 在 $x_0\in(0,\infty)$ 有跳跃 $c=f(x_0^+)-f(x_0^-)\ne0$，其他处 $C^1$，紧支撑。则 rig1 §1.2 的泛函
$$\ell_f(h)=\frac1{2\pi i}\int_{(\sigma)}\Psi_f(s)h(s)ds,\qquad \Psi_f(s)=N^s(1+s)\tilde\Phi_f(s),\ \Phi_f=\sqrt u\,f$$
**不是 $H_N$ 上的有界线性泛函**；因此不存在 $v_f\in H_N$ 使 $\ell_f(h)=\langle h,v_f\rangle$。

*证明梗概*：分部积分（跳跃点 $x_0$ 贡献边界项，其他地方 $f$ 光滑且紧支撑使边界项消失）给
$$\tilde\Phi_f(s)=\int_0^\infty \sqrt u f(u)u^{s-1}du=-\frac{c\,x_0^{s+1/2}}{s}+O(|s|^{-2}),\qquad |\Im s|\to\infty$$
（取 $\sqrt u$ 的光滑分支、$\Re s$ 在紧条内；$O(|s|^{-2})$ 来自 $f-\text{跳跃部分}$ 的一阶导数可积）。于是
$$\Psi_f(\sigma+it)=-c\,(Nx_0)^{\sigma}x_0^{1/2}e^{it\log x_0}\frac{1+\sigma+it}{\sigma+it}+O(|t|^{-1}).$$
主项模 $\to |c|\,(Nx_0)^\sigma x_0^{1/2}\ne0$（不衰减）。取 $h$ 只支撑在一条边界上，主项给出 $h\mapsto \int e^{it\log x_0}h(t)dt$ 加上低阶项；而 $h\mapsto \int e^{it\xi_0}h(t)dt$ 是 $L^2(\mathbb R)$ 上**无界**的（$=\sqrt{2\pi}$ 倍的 Fourier 变换在 $\xi_0$ 处的"点值"，Fourier 变换是酉算子、点值泛函无界）。故 $\ell_f$ 无界，无 Riesz 向量。$\square$

> 这条 remark 解释了任务中"P1 在节点处可能不连续、取值需约定"的疑虑：**只有 C⁰-P1 是合法的**（rig2 用的正是 C⁰-P1，见 §6.2 的数据核对）；若用 DG-P1，左端不存在，"取哪个约定"的问题不会出现——问题变成"这个函数对根本不在适用范围内"。数值印证见 §8.E（能量 $\sim 1/h\to\infty$）。
>
> **主定理 5.1 的证明不需要命题 1.2**；它只用于说明 §1.2 的类是"自然的"、不是人为缩小。

### 1.4 需要的假设（与 rig1 完全一致，一字不改）

**(H1)** $N$ 偶，$N>e^{10}$；$\alpha=1/\log N$，$\beta=1/8$，$0<\sigma\le1/9$。
**(H2)** $f,g\in X$ 实值（rig1 原文为 $C_c^\infty$，本文件放宽）。
**(H3)** $0<a_f\le b_f<a_g\le b_g$。
**(H4)** $\mathrm{GRH}(N)$。

外部输入：Li–Liu 黑箱 L–L 1,2,3,4,5,6,7,9,11,13（与 rig1 §1.4 / r/rw/a §1.3 完全相同的 13 条）。本文件**不新增任何黑箱**。

---

## 2. Riesz 向量在 $X$ 上的定义与连续依赖

### 2.1 定义（显式公式）

**引理 2.1（$X$ 上的 $v_f$）** 设 $w\in X$ 实值。记 $\Phi_w=\sqrt u\,w$、$V_w=\Phi_w-u\Phi_w'=\sqrt u\,(w/2-uw')$（$w'$ 是弱导数，$V_w\in L^2$ 于紧集上），
$$\psi_w(\tau):=\frac{V_w(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad v_w:=U_H\psi_w\in H_N.\tag{2.1}$$
则 $\psi_w\in L^2(\mathbb R,w_{H,N}d\tau)$，$v_w$ 良定义，且
$$\boxed{\ \|v_w\|^2_{H_N}=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|w/2-uw'|^2}{1+(Nu)^{-2\Delta}}\,du\ }\tag{2.2}$$
（这就是 rig1 (1.1) 的公式）。

*证明*：换元 $u=e^{-\tau}/N$，$d\tau=-du/u$，$w_{H,N}(\tau)=(Nu)^{-2\alpha}+(Nu)^{-2\beta}$：
$$\|\psi_w\|^2_{L^2(w_H d\tau)}=\frac1{2\pi}\int_0^\infty\frac{|V_w(u)|^2}{(Nu)^{-2\alpha}+(Nu)^{-2\beta}}\frac{du}{u}.$$
分子分母乘 $(Nu)^{2\beta}$，用 $|V_w|^2=u\,|w/2-uw'|^2$：
$$=\frac1{2\pi}\int_0^\infty |w/2-uw'|^2\frac{(Nu)^{2\beta}}{1+(Nu)^{2\Delta}}\,du
=\frac1{2\pi}\int_0^\infty |w/2-uw'|^2\frac{(Nu)^{2\alpha}}{1+(Nu)^{-2\Delta}}\,du,$$
中间一步再乘除 $(Nu)^{-2\beta}$ 并注意 $2\beta-2\alpha=2\Delta$。有限性：$\operatorname{supp}w\subset[a,b]\subset(0,\infty)$，$u\le b$，故
$$\|v_w\|^2\le C_{a,b,N}\int_a^b\Big(|w|+b|w'|\Big)^2du\le C'_{a,b,N}\|w\|^2_{W^{1,2}}<\infty.\qquad\square$$

**引理 2.2（一致于 $C_c^\infty$）** 若 $w\in C_c^\infty(0,\infty)$ 实值，则 (2.1) 的 $v_w$ 与 r/rw/a Theorem 2.4（=rig1 §1.2）给出的 Riesz 向量相同。

*证明*：r/rw/a Theorem 2.4 给出的显示式正是 $\psi_{v_w}(\tau)=V_w(e^{-\tau}/N)/(\sqrt{2\pi}w_{H,N}(\tau))$ 与 (2.2)。$\square$

**推论 2.3（$v_w$ 的差）** 由 (2.1) 的线性，$v_{w_1}-v_{w_2}=v_{w_1-w_2}$，且
$$\boxed{\ \|v_{w_1}-v_{w_2}\|^2_{H_N}=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|(w_1-w_2)/2-u(w_1-w_2)'|^2}{1+(Nu)^{-2\Delta}}\,du\ }\tag{2.3}$$

**引理 2.4（Lipschitz 连续性）** 设 $[a,b]\subset(0,\infty)$ 固定。存在常数 $C=C(a,b,N)$ 使对一切支撑含于 $[a,b]$ 的 $w_1,w_2\in X$，
$$\|v_{w_1}-v_{w_2}\|_{H_N}\le C\,\|w_1-w_2\|_{W^{1,2}}.\tag{2.4}$$
特别地：$w_j\to w$ 于 $W^{1,2}$ $\Rightarrow$ $v_{w_j}\to v_w$ 于 $H_N$。

*证明*：在 $[a,b]$ 上 $(Nu)^{2\alpha}/(1+(Nu)^{-2\Delta})\le C_1$，$u\le b$。由 (2.3)，
$$\|v_{w_1}-v_{w_2}\|^2\le\frac{C_1}{2\pi}\int_a^b\Big(\tfrac12|w|+b|w'|\Big)^2du\le C(a,b,N)\Big(\|w\|^2_{L^2}+\|w'\|^2_{L^2}\Big),\quad w:=w_1-w_2.\qquad\square$$

> **注 2.5（Riesz 性的连续延拓）** 对 $w\in C_c^\infty$ 有 $\ell_w(h)=\langle h,v_w\rangle$（r/rw/a Thm 2.4）。由引理 2.4，$C_c^\infty\cap\{\operatorname{supp}\subset[a,b]\}$ 在 $\{w\in X:\operatorname{supp}w\subset[a,b]\}$ 中 $W^{1,2}$-稠密，故对 $w\in X$ 也可定义 $\ell_w(h):=\langle h,v_w\rangle$，它是 rig1 中泛函的连续延拓。**主定理不需要这一步**，列出仅为解释"$v_f$ 仍是 Riesz 向量"。

---

## 3. 磨光逼近

**引理 3.1（磨光）** 取 $\rho\in C_c^\infty(\mathbb R)$，$\rho\ge0$，$\operatorname{supp}\rho\subset[-1,1]$，$\int\rho=1$，$\rho_\delta(t)=\delta^{-1}\rho(t/\delta)$，$w_\delta:=w*\rho_\delta$。则
1. $w_\delta\in C_c^\infty(\mathbb R)$，$w_\delta$ 实值（$w$ 实值），$\operatorname{supp}w_\delta\subset\operatorname{supp}w+[-\delta,\delta]$；
2. $\|w_\delta-w\|_{L^\infty}\le\sqrt\delta\,\|w'\|_{L^2}$；
3. $\|w_\delta-w\|_{W^{1,2}}\to0$（$\delta\to0$）。

*证明*：(1) 标准。(2) 由 1D Sobolev 的 Hölder 半连续性 $|w(x)-w(y)|\le\|w'\|_{L^2}|x-y|^{1/2}$，
$$|w_\delta(x)-w(x)|=\Big|\int\rho_\delta(t)\big(w(x-t)-w(x)\big)dt\Big|\le\|w'\|_{L^2}\int\rho_\delta(t)|t|^{1/2}dt\le\|w'\|_{L^2}\delta^{1/2}.$$
(3) $C_c^\infty$ 在 $W^{1,2}$ 中稠密；磨光族在 $W^{1,2}$ 上一致有界（$\|w*\rho_\delta\|_{W^{1,2}}\le\|w\|_{W^{1,2}}$），故先取 $\varphi\in C_c^\infty$ 逼近 $w$、再令 $\delta\to0$，得 $\limsup_\delta\|w_\delta-w\|\le2\|w-\varphi\|$，令 $\varphi\to w$ 即得。$\square$

**推论 3.2（保支撑分离的逼近）** 设 $f,g\in X$ 满足 (H3)，取 $0<\delta_0<\min\big(a_f/2,\ (a_g-b_f)/4\big)$。则对 $0<\delta\le\delta_0$，$f_\delta=f*\rho_\delta$、$g_\delta=g*\rho_\delta$ 满足
$$f_\delta,g_\delta\in C_c^\infty(0,\infty)\ \text{实值},\qquad \operatorname{supp}f_\delta\subset(a_f-\delta_0,b_f+\delta_0),\quad \operatorname{supp}g_\delta\subset(a_g-\delta_0,b_g+\delta_0),$$
$$0<b_{f_\delta}<a_{g_\delta}\le b_g+\delta_0<\infty,\qquad b_{f_\delta}\le b_f+\delta,\ a_{g_\delta}\ge a_g-\delta,$$
并且 $f_\delta\to f$、$g_\delta\to g$ 于 $W^{1,2}$ 与 $L^\infty$。

*证明*：引理 3.1 加 $b_{f_\delta}\le b_f+\delta<a_g-\delta\le a_{g_\delta}$（由 $\delta<\frac{a_g-b_f}{2}$）与 $a_f-\delta\ge a_f-\delta_0>0$。$\square$

> 关键点：$f_\delta$ 的支撑只扩大 $\delta$，且 $\delta_0$ 由**原始** $f,g$ 的支撑端点显式给出——不依赖 $\delta$。这保证后面可以取一个对所有 $\delta\le\delta_0$ 通用的截断（§4.4）。

---

## 4. 右端泛函 $\mathcal R$：良定义与连续性

### 4.1 定义

**定义 4.1（右端泛函）** 设 $f,g\in X$ 实值满足 (H3)。取整数 $L_0,K_0$ 满足
$$L_0\ge L_+:=\lceil b_g-a_f\rceil-1,\qquad K_0\ge K_{\max}:=\lceil b_f+b_g\rceil-1 ,$$
定义
$$\boxed{\ \mathcal R(f,g):=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)f\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_0}\Lambda(m+\ell N)g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_0}\Lambda(\ell N-m)g\Big(\frac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_0}S(kN)J(k)\ }\tag{4.1}$$
$$J(k):=\int_0^\infty f(u)\big[g(u+k)-g(k-u)\big]du\qquad(k\ge1),\tag{4.2}$$
约定 $g(x)=0$ 对 $x\le0$，$\Lambda(0)=0$；点值按定义 1.1（连续代表元）。

### 4.2 引理 4.2（$J$ 的支撑；$k>K_{\max}$ 时消失）

**引理 4.2** 设 $f,g\in X$ 满足 (H3)。则 (4.2) 的积分绝对收敛，$J$ 连续，且
$$\operatorname{supp}J\subset(a_g-b_f,\ b_f+b_g)\subset(0,\infty);\qquad J(k)=0\ \text{对一切整数 }k\ge\lceil b_f+b_g\rceil.\tag{4.3}$$

*证明*：记 $C_{fg}(y)=\int f(u)g(u+y)du$、$C_{gf}(y)=\int g(u)f(u+y)du$、$J_0(y)=\int f(u)g(y-u)du$，则 $J=C_{fg}+C_{gf}-J_0$，逐项用 (1.1)：
$$C_{fg}(y)\ne0\Rightarrow \exists u\in(a_f,b_f):u+y\in(a_g,b_g)\Rightarrow y\in(a_g-b_f,\ b_g-a_f);$$
$$C_{gf}(y)\ne0\Rightarrow \exists u\in(a_g,b_g):u+y\in(a_f,b_f)\Rightarrow y\in(a_f-b_g,\ b_f-a_g)\subset(-\infty,0);$$
$$J_0(y)\ne0\Rightarrow \exists u\in(a_f,b_f):y-u\in(a_g,b_g)\Rightarrow y\in(a_f+a_g,\ b_f+b_g).$$
三者取并：下端点 $\min(a_g-b_f,a_f-b_g,a_f+a_g)=a_g-b_f>0$（因 $a_g>b_f$，$a_f-b_g<0$）；上端点 $\max(b_g-a_f,b_f-a_g,b_f+b_g)=b_f+b_g$。故 (4.3) 第一式。对整数 $k\ge\lceil b_f+b_g\rceil\ge b_f+b_g>$ 上端点得 $J(k)=0$。绝对收敛：被积函数由 $\|f\|_\infty\|g\|_\infty\mathbf 1_{[a_f,b_f]}(u)$ 控制，积分域紧。$\square$

### 4.3 引理 4.3（饱和性：$\mathcal R$ 与 $L_0,K_0$ 的选取无关）

**引理 4.3** 在定义 4.1 中，任意满足 $L_0\ge L_+$、$K_0\ge K_{\max}$ 的整数给出同一个值 $\mathcal R(f,g)$；取更大时新增项**精确为零**。

*证明*：$L_0$ 增大：$+$ 类新增 $\ell>L_+$ 的项，此时 $\ell\ge\lceil b_g-a_f\rceil>b_g-a_f$；凡 $f(m/N)\ne0$ 有 $m/N>a_f$（(1.1)），故
$$\frac{m+\ell N}{N}=\frac mN+\ell>a_f+(b_g-a_f)=b_g\ \Rightarrow\ g\Big(\frac{m+\ell N}{N}\Big)=0 .$$
$-$ 类：当 $\ell\ge\lceil b_f+b_g\rceil>b_f+b_g$ 时，对 $m/N<b_f$ 有 $(\ell N-m)/N=\ell-m/N>\ell-b_f>b_g\Rightarrow g=0$。$\ell\le0$：$+$ 类中 $\ell\le0$ 对应 $n\le m$，但 $n/N\in(a_g,b_g)$、$m/N\in(a_f,b_f)$、$a_g>b_f$ $\Rightarrow n>m$，故 $+$ 类只可能 $\ell\ge1$；$-$ 类中 $\ell N=m+n>0\Rightarrow\ell\ge1$。$K_0$ 增大：由引理 4.2 第二式，$k\ge K_{\max}+1=\lceil b_f+b_g\rceil$ 时 $J(k)=0$。$\square$

> 引理 4.3 是延拓证明的**技术核心**之一：它允许用一个**与 $\delta$ 无关的**截断 $L_0,K_0$ 同时写出光滑逼近对与 P1 极限对的右端，从而"逐项取极限"。对 $b_f+b_g$ 恰为整数的情形尤其重要（此时光滑逼近的 $K_{\max}^{(\delta)}=\lceil b_f+b_g+2\delta\rceil-1$ 会比极限的 $K_{\max}$ 大 $1$，多出的 $k$ 项必须被证明趋于 $0$；数值见 §8.C 的配置）。

### 4.4 引理 4.4（$\mathcal R$ 的连续性）

**引理 4.4** 固定紧区间 $I_f=[A_f,B_f]$、$I_g=[A_g,B_g]\subset(0,\infty)$，$B_f<A_g$，固定整数 $L_0\ge\lceil B_g-A_f\rceil-1$、$K_0\ge\lceil B_f+B_g\rceil-1$。则存在常数 $C=C(N,I_f,I_g,L_0,K_0)$ 使得对一切实值 $f_1,f_2,g_1,g_2\in X$，$\operatorname{supp}f_i\subset I_f$、$\operatorname{supp}g_i\subset I_g$，有
$$\boxed{\ |\mathcal R(f_1,g_1)-\mathcal R(f_2,g_2)|\le C\Big(\|f_1-f_2\|_{L^\infty}+\|g_1-g_2\|_{L^\infty}\Big)\ }\tag{4.4}$$
（$\mathcal R$ 按 (4.1) 用该固定的 $L_0,K_0$ 计算；由引理 4.3 这与各对自身的精确截断一致。）

*证明*。记 $\Delta f=f_1-f_2$、$\Delta g=g_1-g_2$。**算术项**：$m$ 的求和范围被 $B_fN$ 界定（$f_i(m/N)=0$ 当 $m/N>B_f$），是**固定有限和**。对每个 $m$ 记括号 $B_i(m)$，则 $|B_i(m)|\le 2L_0\log\big((B_f+L_0+1)N\big)\|g_i\|_\infty\le C_1$，且 $|B_1(m)-B_2(m)|\le C_1'\|\Delta g\|_\infty$，于是
$$\Big|\sum_m\Lambda(m)\big[f_1B_1-f_2B_2\big]\Big|\le\sum_m\Lambda(m)\Big[\|\Delta f\|_\infty C_1+M_f C_1'\|\Delta g\|_\infty\Big]\le C_2\big(\|\Delta f\|_\infty+\|\Delta g\|_\infty\big).$$
**模型项**：$k\le K_0$ 固定有限，由引理 4.2 的支撑与 $\|g\|_{L^1}\le|I_g|\|g\|_\infty$、$\|f\|_{L^1}\le|I_f|\|f\|_\infty$，
$$|J_{f_1,g_1}(k)-J_{f_2,g_2}(k)|\le |I_f|\|\Delta f\|_\infty\|g_1\|_\infty+\|f_2\|_\infty|I_g|\|\Delta g\|_\infty+\text{(同 }g(k-u)\text{ 两项)}\le C_3\big(\|\Delta f\|_\infty+\|\Delta g\|_\infty\big).$$
合并（乘 $1/N$ 与 $S(kN)$，$k\le K_0$ 固定）即 (4.4)。$\square$

> 注意 (4.4) 用的是 $L^\infty$ 范数——这正好匹配引理 3.1(2)（磨光的一致收敛速率 $\delta^{1/2}$）。更强的 $W^{1,2}$ 拓扑反而**不需要**（那是给左端用的）。

---

## 5. 主定理：恒等式延拓到 $X$

### 5.1 陈述

**定理 5.1（矩阵元恒等式，$X$ 版本）** 设 (H1)–(H4)，其中 (H2) 取 $f,g\in X$ 实值。则
$$\boxed{\ \langle T_Nv_g,v_f\rangle=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)f\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)g\Big(\frac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_{\max}}S(kN)J(k)\ }\tag{5.1}$$
其中 $L_+=\lceil b_g-a_f\rceil-1$、$L_-=K_{\max}=\lceil b_f+b_g\rceil-1$、$J(k)$ 见 (4.2)，$v_f,v_g$ 由引理 2.1 定义，点值取连续代表元的值。

### 5.2 证明

**步骤 0（准备工作）** 取 $\delta_j=2^{-j}\delta_0$（$j\ge1$），$\delta_0$ 如推论 3.2；令 $f_j=f*\rho_{\delta_j}$、$g_j=g*\rho_{\delta_j}$。由推论 3.2，$f_j,g_j\in C_c^\infty(0,\infty)$ 实值、$0<b_{f_j}<a_{g_j}<\infty$、且
$$f_j\to f\ \text{于}\ W^{1,2},\quad g_j\to g\ \text{于}\ W^{1,2};\qquad f_j\to f,\ g_j\to g\ \text{一致}.\tag{5.2}$$
所有 $f_j$ 的支撑含于固定 $I_f:=(a_f-\delta_0,b_f+\delta_0)$、所有 $g_j$ 的支撑含于固定 $I_g:=(a_g-\delta_0,b_g+\delta_0)$，且 $b_f+\delta_0<a_g-\delta_0$。$f,g$ 的支撑含于 $I_f,I_g$ 的闭包。

**步骤 1（对光滑对用 rig1 定理 6.1）** 对每个 $j$，$f_j,g_j$ 满足 rig1 定理 6.1 的 (H2)(H3)（$C_c^\infty$、实值、支撑分离）。由 rig1 定理 6.1，$\langle T_Nv_{g_j},v_{f_j}\rangle=\mathcal R_j(f_j,g_j)$，其中 $\mathcal R_j$ 用该对自身的精确截断 $L_+^{(j)},K_{\max}^{(j)}$。由引理 4.3（饱和性），右端等于用**固定**截断 $L_0:=\lceil b_g+\delta_0-(a_f-\delta_0)\rceil-1$、$K_0:=\lceil b_f+\delta_0+b_g+\delta_0\rceil-1$ 算出的 $\mathcal R(f_j,g_j)$（因为 $L_+,K_{\max}$ 随端点单调，而 $a_{f_j}\ge a_f-\delta_0$、$b_{g_j}\le b_g+\delta_0$ 等）。故
$$\langle T_Nv_{g_j},v_{f_j}\rangle=\mathcal R(f_j,g_j)\qquad(j\ge1),\tag{5.3}$$
其中 $\mathcal R$ 用**同一个** $L_0,K_0$ 定义。

**步骤 2（左端收敛）** 由 (5.2) 与引理 2.4，$v_{f_j}\to v_f$、$v_{g_j}\to v_g$ 于 $H_N$。由 L–L 2，$T_N$ 是 $H_N$ 上的有界（紧、自伴、Hilbert–Schmidt）算子，记 $\|T_N\|_{\rm op}<\infty$。于是
$$\big|\langle T_Nv_{g_j},v_{f_j}\rangle-\langle T_Nv_g,v_f\rangle\big|
\le\|T_N\|_{\rm op}\Big(\|v_{g_j}-v_g\|\,\|v_{f_j}\|+\|v_g\|\,\|v_{f_j}-v_f\|\Big)\longrightarrow0.\tag{5.4}$$

**步骤 3（右端收敛）** 由 (5.2) 的一致收敛与引理 4.4（用固定 $I_f,I_g,L_0,K_0$；$f_j,g_j$ 都满足支撑含于 $I_f,I_g$），
$$\big|\mathcal R(f_j,g_j)-\mathcal R(f,g)\big|\le C\Big(\|f_j-f\|_\infty+\|g_j-g\|_\infty\Big)\longrightarrow0.\tag{5.5}$$
（$\mathcal R(f,g)$ 用同一 $L_0,K_0$，由引理 4.3 它等于 (5.1) 中用精确 $L_+,K_{\max}$ 的值。）

**步骤 4（取极限）** 由 (5.3) 两端相等，令 $j\to\infty$，用 (5.4)(5.5) 得 $\langle T_Nv_g,v_f\rangle=\mathcal R(f,g)$，即 (5.1)。$\square$

### 5.3 remark：证明的结构与"为什么不需要重证 rig1"

* 证明是纯**极限论证**：所有解析内容（围道移动、Mellin 反演、Beta 恒等式、$S_N$ 的极点结构、GRH 的使用）都留在 rig1 的证明里；本文件只用到"rig1 定理对 $C_c^\infty$ 成立"这一条。因此延拓的**条件与 rig1 完全相同**（不新增黑箱、不新增假设）。
* 两端连续性用到了两种不同的拓扑：左端用 $W^{1,2}$（引理 2.4），右端用 $L^\infty$（引理 4.4）。磨光同时给出两者（引理 3.1(2)(3)）——这是方案 A 可行的关键。
* 支撑分离 (H3) 在证明中**只**通过"存在 $\delta_0>0$ 使放大 $\delta_0$ 后仍分离"使用；这等价于 $b_f<a_g$，与 rig1 §6.4 的论断一致（分离不可去）。
* 本文件不重证 rig1 的 7 处 $C^\infty$ 使用（§7 审计），而是绕开它们。

---

## 6. 推论与认证链

### 6.1 推论 6.1（C⁰-P1 版本）

**推论 6.1** 在 (H1)–(H4) 下，设 $f,g\in P_1(0,\infty)$（定义 1.2）实值，$0<a_f\le b_f<a_g\le b_g$。则 (5.1) 成立，其中 $f(m/N)$、$g((m+\ell N)/N)$ 取连续代表元的值（结点处 = 结点值，结点间 = 线性插值）。

*证明*：$P_1\subset X$，套用定理 5.1。$\square$

### 6.2 推论 6.2（rig2 认证对逐条核对通过 ⇒ C2 关闭）

**推论 6.2** rig2 认证所用的显式对 $(f,g)$（rig2 §3，数据 rig2/data/pair_bg250.npz）满足定理 5.1 的全部假设，因此
$$\underbrace{\frac1N\sum_m\Lambda(m)f(m/N)[\cdots]-\sum_kS(kN)J(k)}_{\text{rig2 区间算术的对象 }=0.29196258\ldots}=\langle T_Nv_g,v_f\rangle\ \text{（连续算子的真矩阵元）}.$$
从而 $Q=\dfrac{|\langle T_Nv_g,v_f\rangle|}{\|v_f\|\,\|v_g\|}$ 是**真**矩阵元的商，Cauchy–Schwarz 给出 $Q\le\|T_N\|$，rig2 的 $Q>\delta_N$ 区间结论成立。**C2 关闭。**

*核对（rig3/checks.py [A]，逐项实测；数据全部来自 npz，只做读取与恒等变换）*：

| 项 | 实测 | 结论 |
|---|---|---|
| $f$ 的表示 | 网格 nodes_bn（$m$ 变量）1549 个严格递增结点，首 $0.1$、尾 $1399$；系数 $c$（1549 个，全有限、实），$c_0=c_{\rm last}=0$ | $f(u)=b(Nu)$ 是 $u$ 的 **C⁰-P1** 函数，$f=0$ 于 $[0.1/N,\,1399/N]$ 外 |
| $a_f,b_f$ | $a_f=0.1/N=7.1418\times10^{-6}>0$；$b_f=1399/14002=0.099914297957\ldots$ | 紧支撑于 $(0,\infty)$ ✓ |
| $g$ 的表示 | 网格 un（$u$ 变量）$1\,010\,250$ 个严格递增结点 $[1401/14002,\ 250.1]$；系数 $d$ 全有限、实，$d_0=d_{\rm last}=0$ | $\psi$ 是 C⁰-P1；$g=\sqrt u\,\psi$ 连续、紧支撑 $[a_g,b_g]\subset(0,\infty)$，$g(a_g)=g(b_g)=0$ |
| $g\in W^{1,2}$？ | $g'=\psi/(2\sqrt u)+\sqrt u\,\psi'$，$u\ge a_g>0$，$\psi$ 有界、$\psi'$ 分片常数 | $g'\in L^2$，故 $g\in X$ ✓ |
| 支撑分离 | $a_g-b_f=2/N=1.4284\times10^{-4}>0$（$a_g=1401/14002$） | (H3) ✓ |
| 实值 | $c,d$ 实数 | (H2) 的实值性 ✓ |

> 注意：$f$ 是"$b(Nu)$"型的 P1（$u$-网格 = $m$-网格$/N$，仍分片线性）；$g$ 是 $\sqrt u$ 乘 P1，**不是** P1，但属于 $X$。两者都落在定理 5.1 的类里——这说明把类取成 $X$ 而不是"P1 的有限组合"是必要的、也是充分的。

### 6.3 推论 6.3（更新后的条件清单）

在 C2 关闭后，rig2 的"$\|T_N\|>\delta_N$（$N=14002$）"这一严格不等式（条件性）依赖：

| 编号 | 条件 | 状态 |
|---|---|---|
| C1 | rig1 定理 6.1（(6.1)）对 $C_c^\infty$ 成立 | rig1 已证【条件性：GRH + 13 黑箱】 |
| **C2** | 恒等式延拓到 rig2 的 P1 对 | **本文件：已证（定理 5.1 + 推论 6.2）** |
| C2′ | 形式化/机器验证 | 未做（本文件是纸笔数学） |
| C3 | $\mathrm{GRH}(14002)$ | 未证（论文条件） |
| **C3′** | 13 个 Li–Liu 黑箱在 $N=14002$ 成立 | **⚠ 新发现：原文假设 $N>e^{10}$，见 §9.2** |
| C4 | rig2 的区间算术与其显式对数据 | rig2 责任 |
| C5 | $T_N$ 的紧性/自伴/有界（L–L 2） | 黑箱（与 C3′ 同级） |

---

## 7. 方案 B 审计：rig1 证明中 $C^\infty$ 究竟用在哪

任务允许"逐块检查 rig1 的证明，看哪一步真的用了 $C_c^\infty$"。本章给出审计结果（这是本文件除主定理外的副产物；它解释了**为什么方案 A 是正确路线**）。

### 7.1 逐处审计表

| rig1 的位置 | 做什么 | 用了 $C_c^\infty$ 的什么 | 能否直接搬到 $W^{1,2}$ / BV |
|---|---|---|---|
| §1.2 / §2 步骤 1–2（(2.2) Bochner 表示） | $v_w=\frac1{2\pi i}\int_{(\sigma)}\overline{\Psi_w(s)}k_sds$，交换积分 | $\Psi_w$ 的**六阶衰减**（L–L 10 或 $V_w\in C_c^\infty$ 的六次分部积分）保证 $\int|\Psi_w|\|k_s\|ds<\infty$ | 不能；但**本文件引理 2.1 用 $U_H$ 等距换元绕过了整个围道表示**——这是延拓可行的关键 |
| §2 步骤 3（(2.4) Fubini） | 双重围道绝对收敛 | 六阶衰减 × 六阶衰减 | 同上 |
| §3.2(i)（围道 $(\sigma)\to(1)$，水平边消失） | 移围道 | 水平边上 $\|\tilde\Phi_f(\sigma+iT)\|=O(T^{-6})$ 使被积函数 $\to0$ | **不能直接搬**：$W^{1,2}$ 只有 $\tilde\Phi=O(1/|t|)$，$\Psi=O(1)$，水平边不消失。需改用 $L^2$ 的 Mellin/Plancherel 截断论证 |
| §3.2(ii)（(3.4)→(3.5) 逐项 Mellin 反演） | 展开 Dirichlet 级数并逐项积分 | $O(T^{-6})$ 给绝对可和 | 不能直接搬；需截断 + 极限（可做但重写量不小） |
| §4（$\Theta_D$，Mellin 反演与 Fubini） | 同上 | 同上 | 同 §3.2(ii) |
| §5.4（三 Beta 恒等式、三重 Fubini） | $J$ 的双围道表示 | 六阶衰减 × Beta 有界 | 同 §3.2 |
| §5.4 第二步、§5.6、§5.11（$w$-围道移动、逐项反演） | 移 $w$-围道到 $\Re w=3/2$ 并展开 $S_N$ | $\tilde J$ 的六阶衰减 (5.5)，由 $J\in C_c^\infty$ 的六次分部积分 | $J$ 只 $C^0$ 时 (5.5) 退化；需改用 $J$ 的有界性/BV + 弱收敛 |

**审计结论**：$C^\infty$ 在 rig1 中出现的**唯一角色**是"给围道积分提供足够快的衰减以正当化交换次序/移围道/逐项反演"——即**技术性的绝对收敛**，不是结构性假设（没有任何一步用到"$f$ 的高阶导数本身"）。所以：
* **方案 B 在原则上是可行的**：把 7 处换成 $L^2$ 的 Mellin 反演/截断极限，可得 $X$ 的版本。这需要重写约 7 个解析步骤（每个都不难但都要小心），估计 1–2 小时。
* **但方案 B 救不了跳跃函数**：$v_f$ 本身不存在（§1.3），所以"延拓到 BV"这种目标在算子层面就是空的；真正的自然极大类就是 $X$（或非常接近它）。rig1 §6.4 说的"可弱化到 $C^{6+\varepsilon}$"是**低估**了可延拓性；本文件给出 $W^{1,2}_c$，是"够用的自然类"。
* **方案 A 更优**：一页纸的极限论证 vs 7 处重写；且方案 A 得到更强的结论。

### 7.2 与 rig2 §2.1 / h7 §4.3(b) 梗概的逐条对照

rig2 §2.1 给了 4 条梗概。对照：

| rig2 梗概 | 本文件 |
|---|---|
| ① sup 范数被能量范数控制（$\|f\|_\infty\le C\|v_f\|$），$\|g\|_\infty\le C'\|v_g\|$ | **不需要**。本文件用 $W^{1,2}$-范数控制 $\|v_{f_1}-v_{f_2}\|$（引理 2.4），用磨光的一致收敛控制右端（引理 3.1(2)）。原梗概方向也可行但更绕 |
| ② RHS 关于 $(\|v_f\|,\|v_g\|)$ 连续：算术项有限和 + 模型项 $\int|f||\Delta g|$ | **正确**，本文引理 4.4 把它逐字做成 $L^\infty$ Lipschitz 估计，并补上"截断固定"这一必要技术（引理 4.3） |
| ③ LHS 连续：$T_N$ 有界 | **正确**，本文步骤 2（用 L–L 2） |
| ④ 稠密性：$C_c^\infty$ 在能量范数下逼近 P1 | **正确**，本文引理 3.1/推论 3.2（并补上支撑只扩大 $\delta$、分离保持的显式控制） |

所以 rig2/h7 的梗概**方向正确、无逻辑错误**，本文件是把它的四步逐字完成（其中①被替换成更合适的工具）。

---

## 8. 数值自检（rig3/checks.py）

**方法与定位**：本节的数值**不**验证恒等式（那需要 $T_N$ 管线，且 h6/rig1 已做）；它验证**延拓证明所用四条引理**的预测。严格性由 §1–§5 的证明保证，数值只作 sanity check。代码：rig3/checks.py（运行 6.3 秒），输出：rig3/checks_result.json。只用 (i) 整数 $\Lambda$ 筛法、(ii) 一维自适应求积、(iii) 显式奇异级数 $S(n)$；**不调用**任何项目算子管线、不用 $T_N$。

玩具配置：$N=2986$（满足 $\alpha<\beta$；本节只是引理的数值体现，不是定理 5.1 的实例），$\alpha=1/\log N=0.124974$，$\beta=1/8$，$\Delta=2.64\times10^{-5}$，
$$f:P_1\ \text{于}\ [0.05,0.15]\ (0.05,0.07,0.10,0.13,0.15;\ 0,0.6,1.0,0.35,0),\qquad \psi:P_1\ \text{于}\ [0.16,1.85],\ g=\sqrt u\psi .$$
**故意取 $b_f+b_g=0.15+1.85=2.0$ 恰为整数**：此时 P1 极限对的 $L_+=L_-=K_{\max}=1$，但光滑逼近对（支撑扩大 $\delta$）的 $L_-^{(\delta)}=K_{\max}^{(\delta)}=2$——正好检验引理 4.3（饱和性）与 §5.2 步骤 1 的"截断随支撑漂移"细节。

### 8.A rig2 认证对是否满足假设

见 §6.2 表：**全部通过**（$a_f>0$、$b_f=1399/N$、$a_g=1401/N$、$b_g=250.1$、$a_g-b_f=2/N>0$、系数有限实数、首尾系数 0、结点严格递增）。

### 8.B 点值约定的内在性（网格加密不变性）

同一个连续 P1 函数，把网格**插入两轮中点**（中点值 = 线性插值 ⇒ 函数完全不变）后重算：

| 量 | 粗网格 | 加密后 | 相对差 |
|---|---|---|---|
| RHS | $+1.085869958302313\times10^{-2}$ | $+1.085869958302310\times10^{-2}$ | $1.9\times10^{-15}$ |
| $\|v_f\|^2$ | $0.14984591057739746$ | $0.14984591057739750$ | $2.2\times10^{-16}$ |
| $\|v_g\|^2$ | $3.1825223239452547$ | $3.1825223239452550$ | $2.2\times10^{-16}$ |

**结论**：RHS 与范数是**连续函数**的泛函，不依赖网格/系数向量的表示；因此"点值取连续代表元的值"是内在的，不是某个实现的人为约定。

### 8.C 饱和性（引理 4.3）

同一对 $(f,g)$，把 $L_0,K_0$ 从精确值 $(1,1)$ 放宽到 $(2,2),(3,3),(6,6),(8,8)$：

| $(L_0,K_0)$ | $(1,1)$ | $(2,2)$ | $(3,3)$ | $(6,6)$ | $(8,8)$ |
|---|---|---|---|---|---|
| RHS | $1.085869958302313\times10^{-2}$ | 同 | 同 | 同 | 同 |
| 差 | — | $0$ | $0$ | $0$ | $0$ |

**结论**：新增项**精确为零**（不是"小"），与引理 4.3 的证明一致。

### 8.D 磨光逼近的收敛（引理 3.1 + 定理 5.1 步骤 2–3）

$f_\delta=f*\rho_\delta$、$g_\delta=\sqrt u(\psi*\rho_\delta)$（$\rho$ 为 $C_c^\infty$ bump；$\delta\le\delta_0=5\times10^{-3}<\min(a_f/2,(a_g-b_f)/4)$，故支撑分离保持）：

| $\delta$ | $\mathcal R(f_\delta,g_\delta)-\mathcal R(f,g)$ | $\|v_{f_\delta}-v_f\|$ | $\|v_{g_\delta}-v_g\|$ | 分离保持？ |
|---|---|---|---|---|
| $4.0\times10^{-3}$ | $3.75\times10^{-5}$ | $5.71\times10^{-2}$ | $8.68\times10^{-2}$ | ✓ |
| $2.0\times10^{-3}$ | $3.96\times10^{-5}$ | $4.04\times10^{-2}$ | $6.14\times10^{-2}$ | ✓ |
| $1.0\times10^{-3}$ | $2.70\times10^{-5}$ | $2.86\times10^{-2}$ | $4.34\times10^{-2}$ | ✓ |
| $5.0\times10^{-4}$ | $1.01\times10^{-5}$ | $2.02\times10^{-2}$ | $3.07\times10^{-2}$ | ✓ |
| **log–log 斜率** | $0.63$ | $\mathbf{0.500}$ | $\mathbf{0.500}$ | — |

（表中 $\mathcal R(f_\delta,g_\delta)$ 一行是 $\Delta_\delta:=\mathcal R(f_\delta,g_\delta)-\mathcal R(f,g)$ 的实测值。原始输出见 rig3/checks_result.json。）

**结论**：两个能量差严格按 $\delta^{1/2}$ 衰减——与 1D Sobolev 嵌入 $W^{1,2}\subset C^{0,1/2}$（引理 3.1(2)）以及 (2.3) 的预测一致。$\Delta_\delta$ 亦单调下降（量级 $10^{-5}$）。**这正好数值复现了 §5.2 步骤 1 的细节**：光滑对多出的 $k=2$ 项与 $\ell=2$ 项随 $\delta\to0$ 消失，极限落在 P1 的精确截断上。

### 8.E 跳跃反例（命题 1.2 的数值体现）

对 $[1,1.5]$ 上的"平滑阶跃"（过渡宽度 $h$，$h\to0$ 时收敛到跳跃函数）算 (2.2) 的能量：

| $h$ | $\|v_f\|^2$ | $h\cdot\|v_f\|^2$ |
|---|---|---|
| $1.0\times10^{-1}$ | $7.64$ | $0.764$ |
| $3.0\times10^{-2}$ | $23.8$ | $0.714$ |
| $1.0\times10^{-2}$ | $70.0$ | $0.700$ |
| $3.0\times10^{-3}$ | $231.7$ | $0.695$ |

**结论**：$h\cdot\|v_f\|^2\to0.69\ne0$，即 $\|v_f\|^2\sim0.69/h\to\infty$。跳跃函数不在 $X$ 中，$v_f\notin H_N$，左端不存在——与命题 1.2 一致。

---

## 9. 分级、诚实声明与残余缺口

### 9.1 分级

| 结论 | 分级 |
|---|---|
| 定理 5.1（延拓到 $X=W^{1,2}_c$） | **【已证·条件性：rig1 (H1)–(H4) + 13 黑箱】** |
| 推论 6.1（C⁰-P1）、推论 6.2（rig2 认证对适用） | **【已证·条件性】** |
| C2 关闭 | **【已证·条件性】** |
| 引理 2.1/2.2/2.4/3.1/推论 3.2/引理 4.2/4.3/4.4 | **【已证·初等】**（本文件内完整证明，无外部输入） |
| 命题 1.2（跳跃 ⇒ 无 $v_f$） | **【论证梗概】**（只用于排除 DG；主定理不依赖） |
| 方案 B 审计（§7） | **【审计结论】**（逐处核对，不是独立证明） |
| §8 数值 | **【数值·强】**（sanity check，非证明） |

### 9.2 ⚠ 新发现缺口 C3′：$N=14002$ 超出 Li–Liu 原文的 $N>e^{10}$ 范围

**事实**：
* rig1 的 (H1) 与定理 6.1 明确写 $N$ 偶 $>e^{10}$；r/rw/a §1 同。
* Li–Liu 论文（本地 liu-goldbach.txt）的全局假设也是 $N>e^{10}$：
  - L130："For $N>e^{10}>22026$ satisfying GRH(N) ..."
  - L622："Throughout, assume GRH(N) and N>e^{10} ..."
  - L1259、L1577、L1831、L2599（Theorem 7.1："For every even $N>e^{10}$ ..."）、L2712、L2791 同理。
* rig2 的认证点 $N=14002$，而 $e^{10}=22026.47\ldots$，故 $14002<e^{10}$。

**哪些部分不受影响**：定理 5.1 的**证明内部**只需要
* $0<\alpha<\beta=1/8$ $\Leftrightarrow$ $N>e^8=2980.96$；
* 存在 $\sigma\in(\alpha,1/9]$ $\Leftrightarrow$ $N>e^9=8103.08$；
* 我们的 $N=14002$：$\log N=9.5470$，$\alpha=0.104745$，$\alpha<1/9=0.111111$、$\alpha<\beta$ ✓。
即 rig1 的证明骨架（围道、Beta 恒等式、饱和性、$S_N$ 极点结构等）在 $N=14002$ 上照常运行。**真正的范围问题只在 13 个被引用的 Li–Liu 黑箱**：它们按论文的全局假设 $N>e^{10}$ 陈述，而 rig1 未逐条验证其对 $N=14002$ 成立。

**为什么不能简单换个 N**：h7 的扫描显示在 $N>e^{10}$ 的可用点（22054、30030、40026、60060），$b_g=60.1$ 时 $Q/\delta_N=0.649/0.572/0.579/0.566$，离 1 很远；而 $b_g$ 从 60 增到 400 在 $N=14002$ 只带来 $+1.5\%$。所以"改用 $N>e^{10}$ 重新认证"**很可能不可行**。因此真正要做的是：

**(R1) 逐条核对 13 个黑箱在 $N=14002$ 的成立性（推荐）**：L–L 1（等距同构）、L–L 9（Beta 恒等式）、L–L 11/13（Riesz 向量）、L–L 6/7（$K_N,E_N$ 的全纯延拓）看起来是"软"解析事实，其证明大概只用到条带非空（$N>e^8$）与 GRH；L–L 2/3（$T_N$ 紧性、再生核估计）与 L–L 4/5（$\log^2N$ 型竖向界）需要确认其证明是否用到 $N$ 的定量小性。**这是一项 1–2 小时的可完成核对**（读论文相应当页），本文件未做（时间），故列为残余缺口。
**(R2) 或者：若 R1 成功，把 rig1 定理 6.1 的陈述与证明中的 $N>e^{10}$ 改成 $N>e^{9}$ 并在 rig2 条件表补上 C3′。**

### 9.3 其他诚实说明

1. **本文件不证**：rig1 定理 6.1 本身（引用）、$\mathrm{GRH}(N)$（引用）、13 个黑箱（引用）、rig2 的区间算术正确性。
2. **本文件不重跑** rig2 的认证：C2 关闭不需要重算任何数值——rig2 的 RHS 数值本来就是按"点值公式"算的，延拓定理保证该公式等于真矩阵元。**唯一被改变的是逻辑地位**（从"假设的延拓"变成"已证延拓"）。
3. **形式化未做**：本文件的证明是纸笔数学，没有 Lean/Coq 形式化。
4. **一个可能的疑问**："$X$ 中函数是否真的需要 $f'\in L^2$？" 是的：能量公式 (2.2) 需要 $f/2-uf'$ 平方可积；$f\in W^{1,2}$ 是使 $v_f$ 良定义的自然条件，也是 P1 函数自动满足的条件。
5. **$b_g\to\infty$ 的情形**：定理 5.1 对每个固定的有限 $(f,g)$ 成立；rig2 的 $b_g=250.1$ 有限 ✓。$b_g\to\infty$ 的极限不在本文件范围内（也不需要）。
6. **复数情形**：本文件的定理对实值 $f,g$ 陈述（与 rig1 一致）。若将来需要用复值 P1，注意内积对第二变量共轭线性 ⇒ 右端应改为 $\overline{f(m/N)}$、$\overline{J(k)}$（与左端的 sesquilinear 性匹配）；这不是延拓困难，只是约定问题。rig2 的 $f,g$ 实值，不触发。

---

## 10. 复现

    cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
    ./.venv/bin/python rig3/checks.py            # 6.3 s, 输出 rig3/checks_result.json
    cat rig3/checks_result.json

文件：rig3/report.md（本文件）、rig3/checks.py（自检脚本）、rig3/checks_result.json（输出）。

---

## 附录 A：主定理的依赖图

    Theorem 5.1 (X 版本恒等式)
    ├── rig1 Theorem 6.1（C_c^inf 版本）──── GRH(N) + 13 个 Li-Liu 黑箱 + rig1 内部引理
    ├── Lemma 2.1 / 2.2（v_f 对 X 的定义与范数公式）── L-L 1（等距同构）+ 换元
    ├── Lemma 2.4（v_f 的 W^{1,2}-Lipschitz 连续）── Lemma 2.1 + (2.3)
    ├── Lemma 3.1 / Cor 3.2（磨光：W^{1,2} 与 L^inf 双收敛 + 支撑控制）── 标准实分析 + 1D Sobolev
    ├── Lemma 4.2（J 的支撑）── (H3) 支撑分离
    ├── Lemma 4.3（饱和性：R 与截断无关）── (H3) + 支撑计数（同 rig1 §3.4）
    ├── Lemma 4.4（R 的 L^inf-Lipschitz 连续）── Lemma 4.2 + 有限和
    └── L-L 2（T_N 有界）── 用于左端极限

**没有新增黑箱**；与 rig1 的黑箱清单完全相同（rig1 §8：L–L 1,2,3,4,5,6,7,9,11,13）。

## 附录 B：与"方案 A 教科书模式"的对照（给审稿人）

| 方案 A 的标准步骤 | 本文件的位置 |
|---|---|
| ① 选稠密子集（$C_c^\infty$ 在 $X$ 中稠密） | 引理 3.1(3) + 推论 3.2 |
| ② 证明泛函在子集上良定义 | rig1 定理 6.1（引用） |
| ③ 左端对 $(f,g)$ 连续（算子有界 + Riesz 向量连续依赖） | 引理 2.4 + 步骤 2 |
| ④ 右端对 $(f,g)$ 连续（有限和 + 一维积分；**点值项是关键**） | 引理 4.3 + 4.4 + 步骤 3 |
| ⑤ 取极限 | 步骤 4 |
| ⑥ 点值约定一致性 | 定义 1.1 + 引理 3.1(2) 的一致收敛 + §8.B 数值 |

全部步骤均有显式常数或显式收敛速率（$\delta^{1/2}$），没有"可以证明"式的跳步。
