# rig1/report.md — 一般 $(f,g)$ 矩阵元恒等式的严格证明（取消 $b_f+b_g\le 2$）

**任务**：task-56　**日期**：2026-11-26　**执行**：rig1　**写入目录**：rig1/
**必读已读**：r/rw/a/report.md（全文，含 Theorem 4.7 + Lemma 4.2–4.6）、h5/report.md（Step 1 §1）、s/d/report.md（§1 逐条核对表）、h6/report.md（离散恒等式校验）、h7/report.md（$\delta_N$ 更正与数值）、当前有效结论.md。
**口径**：论文口径 $g_\chi$；$D_N$ 未构造（本文件是解析证明，无任何数值管线依赖）；没有用 Dirichlet 级数代真围道；没有用 batch_PN。
**配套数值核对**：rig1/checks.py（运行 ./.venv/bin/python rig1/checks.py；输出见 §9 与 rig1/checks.out）。它只用 (i) 整数 $\Lambda$ 筛法、(ii) 一维求积、(iii) Euler 乘积，**不调用**任何项目算子管线。

---

## 0. 结论、判决与分级（速览）

### 0.1 一句话判决

> **【已证·条件性】** 在 $\mathrm{GRH}(N)$ 与同一组 Li–Liu 黑箱（与 r/rw/a §1.3 完全一致的 13 条）之下，**对一切实值 $f,g\in C_c^\infty(0,\infty)$，只要支撑严格分离且 $f$ 在左（$b_f<a_g$）**，矩阵元恒等式
> $$\langle T_Nv_g,v_f\rangle=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)f\!\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)\,g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)\,g\Big(\frac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_{\max}}S(kN)J(k)$$
> 成立，其中 **不再有任何 $b_f+b_g\le 2$ 型限制**；$L_\pm$ 与 $K_{\max}$ 的显式值见 §3.2 与 §5.7：
> $$L_+=\lceil b_g-a_f\rceil-1,\qquad L_-=K_{\max}=\lceil b_f+b_g\rceil-1 ,\qquad J(k)=\int_0^\infty f(u)\big[g(u+k)-g(k-u)\big]du .$$
> 这是整个 RIG 项目的第一块基石：**"$u$ 可以到 $\infty$" 不引发任何无穷级数**，$k$ 的截断是 $O(b_f+b_g)$ 的有限整数，$\ell$ 的类是有限个整数类。

### 0.2 相对 h5 §1.5 的三处更正／加强（独立复核结论）

| # | h5 的陈述 | 本文件的结论 | 影响 |
|---|---|---|---|
| (a) | $L_+\le\lceil b_g\rceil-1$，$L_-$ 的 $\ell\in(a_g,b_f+b_g)$ | **饱和上界** $L_+=\lceil b_g-a_f\rceil-1$；$+$ 类精确范围 $\ell\in(a_g-b_f,\,b_g-a_f)$，$-$ 类精确范围 $\ell\in(a_f+a_g,\,b_f+b_g)$ | 只是更紧；**不影响**恒等式，但影响"每类 $\ell$ 的有效权重"的数值实现（h5/h6 用精确开区间判据，已正确） |
| (b) | "$\int J=0$ 无条件成立" | **正确**，且可加强：对任意 $f,g\in L^1(0,\infty)$（**不需要**支撑分离、不需要 $b_f+b_g\le2$、不需要 GRH）都有 $\int_0^\infty J=0$；本文件给完整证明（§5.2） | 确认 $w=1$ 极点可去性对一般 $(f,g)$ 成立 |
| (c) | $S_N(w)=\zeta(w)\prod_{p\mid N}(1-p^{-w})\prod_{p\nmid N,p>2}[(1-c_p)+(A_p-2+2c_p)p^{-w}]$ | 局部因子写错：正确应为 $(1-c_p)+p(p-1)^{-2}p^{-w}$；但**极点结构结论不变**（$\Re w>0$ 内唯一单极点 $w=1$，留数 $N/\varphi(N)$，与 L–L Lemma 4.3 一致） | 只是 h5 的式子写错；h5 只用"极点位置/阶"，结论不受影响。本文件 §5.5 给正确推导并对留数 $N/\varphi(N)$ 给出证明与数值核对（§9 C8） |

> 另：**h5 的 $\delta_N(30030)=0.422441$ 是错的**（$S_{\rm sing}$ 未剥离因子 $2$ 导致漏掉最大奇素因子 $13$），正确值 $\delta_N(30030)=0.4323102395875476$；h6/h7 已逐位复现。这是纯数值实现 bug，**与本文件的恒等式证明无关**（恒等式的系数约定见 §5.5/§10）。

### 0.3 任务四个具体问题的直接回答

1. **P 项：原子范围扩到含 $\ell\ge2$ 的类。** 完整重推：$\Theta_P$ 等于**全部**同余原子类 $n=\ell N\pm m$ 的 $\Lambda$-和（§3.2）。正负号结构**不变**：$m\equiv n$（即 $n=m+\ell N$）取 $+$，$m\equiv-n$（即 $n=\ell N-m$）取 $-$；$\ell\ge2$ 的类不改变符号，只增加有限个位移类。$\ell$ 的范围由两个支撑端点显式给出（不是人为截断，见 §3.4 的"饱和性"）。
2. **D 项：支撑分离条件变化后是否仍为零？** 仍为零，但条件要写准：$\Theta_D=0$ **当且仅当**对一切 $n\ge1$，$(n,N)=1$、$\Lambda(n)\ne0$，都有 $f(n/N)g(n/N)=0$；**充分且实用的条件是 $b_f<a_g$**。**与 $b_f+b_g\le2$ 无关，不用 GRH**（§4）。
3. **K 项：$J(k)\ne0$ 对 $k\ge2$；三 Beta 恒等式与 $w=1$ 极点可去是否仍成立？** 三 Beta 恒等式与 $\int J=0$ **无条件**成立（§5.2、§5.4）；$w=1$ 极点**永远可去**（留数为零）；$J(k)$ 对 $2\le k<b_f+b_g$ **一般不为零**（§5.8 给显式反例：$b_f+b_g=2.6$ 时 $J(2)=-\int f(u)g(2-u)du\ne0$）。所以 $K$ 项**不再为零**，而是**有限和** $\sum_{k=1}^{K_{\max}}S(kN)J(k)$。
4. **收敛性/截断：** $L_+=\lceil b_g-a_f\rceil-1\le\lceil b_g\rceil-1$，$L_-=K_{\max}=\lceil b_f+b_g\rceil-1$，都只依赖 $(f,g)$ 的支撑、**与 $N$ 无关**；整个右端是"$O(b_fN)$ 个 $\Lambda$-项 + $O(b_f+b_g)$ 个一维积分"（§7）。这就是 h4 "盲区不是恒等式的墙"的确切内容。

### 0.4 分级与缺口

| 块 | 内容 | 等级 | 依据 |
|---|---|---|---|
| §2 | 矩阵元 = 双围道残差积分（Prop 3.3 的支撑无关版） | 【已证·条件性】 | r/rw/a §3.2 完整证明（本文件按同样四步重述；**支撑条件完全没用到**） |
| §3 | P 项 = 全部 $\ell$ 类原子和 | 【已证·条件性：GRH(N)】 | $\mathrm{GRH}(N)$ 只在此处进入（围道 $(\sigma)\to(1)$ 无极点 + 竖直界）；正交性 + Mellin 反演 + 支撑计数 |
| §4 | $\Theta_D=0$ | **【已证】无条件** | 只用 $b_f<a_g$ |
| §5.2 | $\int J=0$（$w=1$ 可去） | **【已证】无条件** | 双重积分分割（Fubini） |
| §5.4–5.7 | $\Theta_K=\sum_{k=1}^{K_{\max}}S(kN)J(k)$ | 【已证·条件性】 | 三 Beta 恒等式（L–L 9）+ $S_N$ 极点结构（本文件 §5.5 自证）+ 整函数性/六阶衰减 |
| §6 | 主定理 | **【已证·条件性】** | 以上全部 |
| 缺口 | Li–Liu 黑箱未重证（§8）；$\mathrm{GRH}(N)$ 未证；**支撑分离不能取消**（见 §6.4） | 与 r/rw/a 同级；**无"新项失控"型缺口** |

**判据判决：完整证明成立 ⇒ 恒等式【已证·条件性】。RIG 项目可以继续（本块不再是 gate）。**

---

## 1. 记号、假设与外部输入

### 1.1 条带、Hardy 空间、算子（沿用 r/rw/a §1.1–1.2，逐字）

固定**偶数** $N>e^{10}$，$\alpha=\alpha_N=1/\log N$，$\beta=1/8$，$\Delta=\beta-\alpha$，
$$S_N=\{s:\alpha<\Re s<\beta\},\quad H_N=H^2(S_N),\quad \Gamma_N=(\alpha+i\mathbb R)\sqcup(\beta+i\mathbb R),$$
内积 $\langle h_1,h_2\rangle_{H_N}=\int_{\Gamma_N}h_1(s)\overline{h_2(s)}\,|ds|$（对第一变量线性）。记 $w_{H,N}(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}$。由 L–L 1（Lemma 5.2），$U_H\psi(s)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)e^{s\tau}d\tau$ 是 $L^2(\mathbb R,w_{H,N}d\tau)\to H_N$ 的等距同构。

按 L–L (2.6)(2.11)(2.9)(2.13)：
$$P_N(s,z)=\frac2{\varphi(N)}\sum_{\chi\in X_N^-}g_\chi(s)g_{\bar\chi}(z),\qquad g_\chi(s)=\frac{L'}{L}\Big(\frac12+s,\chi\Big),$$
$$D_N(w)=\sum_{\substack{n\ge1\\(n,N)=1}}\frac{\Lambda^2(n)}{n^{1+w}},\qquad K_N(s,z)=N^{-s-z}S_N(s+z)K_-(s,z),$$
$$S_N(w)=\sum_{k\ge1}\frac{S(kN)}{k^{w}}\ (\Re w>1),\qquad S(N)=2C_2\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},\quad C_2=\prod_{p>2}\Big(1-\frac1{(p-1)^2}\Big),$$
$$K_-(s,z)=B(1/2-s,s+z)+B(1/2-z,s+z)-B(1/2-s,1/2-z).$$
$$E_N(s,z)=P_N(s,z)-D_N(s+z)-K_N(s,z),\qquad (T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}\,h(z)\,|dz| .$$
$X_N^-$ 是模 $N$ 的**一切奇特征**（含非本原，在非单位处取 $0$）。

### 1.2 Riesz 向量与它的显式表示（引自 r/rw/a Theorem 2.4，证明不重证）

对实值 $w\in C_c^\infty(0,\infty)$ 令 $\Phi_w(u)=\sqrt u\,w(u)$，$\tilde\Phi_w(s)=\int_0^\infty\Phi_w(u)u^{s-1}du$，$V_w(u)=\Phi_w-u\Phi_w'=\sqrt u(w/2-uw')$，$\tilde V_w=(1+s)\tilde\Phi_w$，$\Psi_w(s)=N^s\tilde V_w(s)$。对 $\alpha<\sigma<\beta$ 定义
$$\ell_w(h)=\frac1{2\pi i}\int_{(\sigma)}\Psi_w(s)h(s)ds,\qquad \ell_w(h)=\langle h,v_w\rangle\ (h\in H_N).$$
由 L–L 11，$\ell_w$ 连续且与 $\sigma$ 无关，故 $v_w$ 良定义。r/rw/a Theorem 2.4 给出
$$\psi_{v_w}(\tau):=\frac{V_w(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad v_w=U_H\psi_{v_w},\qquad
\lVert v_w\rVert^2=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|w/2-uw'|^2}{1+(Nu)^{-2\Delta}}du .\tag{1.1}$$
**本文件只用 (1.1) 的"存在性 + 显式密度"**，不用数值实现。

### 1.3 假设（本文全部结论的完整前提）

* **(H1)** $N$ 偶数，$N>e^{10}$；$\alpha=1/\log N$，$\beta=1/8$，$0<\sigma\le1/9$（于是 $2\sigma\le2/9<1$、$\sigma<\beta$）。
* **(H2)** $f,g:\mathbb R\to\mathbb R$ 是 $C_c^\infty$，$\mathrm{supp}\,f\subset(0,\infty)$、$\mathrm{supp}\,g\subset(0,\infty)$。记
$$a_f:=\min\mathrm{supp}\,f,\quad b_f:=\max\mathrm{supp}\,f,\quad a_g:=\min\mathrm{supp}\,g,\quad b_g:=\max\mathrm{supp}\,g .$$
* **(H3)**（支撑分离 + 左右次序）$0<a_f\le b_f<a_g\le b_g$。等价写法：$\mathrm{supp}f\cap\mathrm{supp}g=\varnothing$ 且 $f$ 在左。
* **(H4)** $\mathrm{GRH}(N)$：每个导子整除 $N$ 的本原 Dirichlet $L$-函数的所有非平凡零点实部为 $1/2$。

**约定**：$\Lambda(0)=0$（$\Lambda$ 只对正整数定义，遇到 $n\le0$ 的写法一律理解为该项为 $0$）；$g(x)=0$ 对 $x\le0$（由 (H2) 自动）。

> **为什么 (H3) 的次序不损失一般性**：$T_N$ 自伴（L–L 2），且 $f,g$ 实值，故 $\langle T_Nv_g,v_f\rangle=\overline{\langle T_Nv_f,v_g\rangle}$，而下面定理 6.1 的右端在 $f\leftrightarrow g$ 交换下也取复共轭（它实值）。所以若实际是 $g$ 在左，只需把 $(f,g)$ 互换后取共轭。本文件的证明按 $f$ 左 $g$ 右写；**支撑分离本身不可去掉**，见 §6.4。

### 1.4 本文使用的 Li–Liu 黑箱（与 r/rw/a §1.3 完全一致）

| 编号 | 内容（liu-goldbach.txt 行号） | 本文用在哪 | 是否可去 |
|---|---|---|---|
| L–L 1 | Lemma 5.2：Fourier–Laplace 表示到 $H_N$ 的等距同构 | §2（Bochner 表示） | 否（Li–Liu 主体） |
| L–L 2 | Prop 5.3：$T_N$ 紧、自伴、Hilbert–Schmidt | §2、§6.4（自伴） | 同上 |
| L–L 3 | Prop 5.4：再生核 $k_z$、$\lVert k_s\rVert^2\le1/(8d_N(s))$、$\lvert E_N(s,\bar z)\rvert\le\lVert T_N\rVert\lvert1+s\rvert\lvert1+z\rvert/\sqrt{8d_N(s)d_N(z)}$ | §2 步骤 1–3 | 同上 |
| L–L 4 | Prop 3.2：$\mathrm{GRH}(N)$ 下 $P_N$ 在 $\Re s,\Re z>0$ 联合全纯 | §3（$E_N$ 全纯域） | 同上 |
| L–L 5 | Lemma 3.4：$\mathrm{GRH}(N)$ 下 $\lvert g_\chi(\sigma+it)\rvert\ll_I\log^2N(\lvert t\rvert+2)$ | §3.2(i) 水平边消失 | 同上 |
| L–L 6 | Prop 4.4：$K_N$ 无条件全纯延拓到 $\Omega=\{0<\Re s,\Re z<3/2\}$ | §2、§5.4 | 同上 |
| L–L 7 | Prop 4.5：$\mathrm{GRH}(N)$ 下 $E_N$ 在 $\Omega$ 全纯 | §2、§3 | 同上 |
| L–L 8 | Lemma 4.3：$S_N$ 亚纯到 $\Re w>0$，唯一单极点 $w=1$，留数 $N/\varphi(N)$，$\lvert S_N(w)\rvert\ll\frac N{\varphi(N)}(1+\lvert\Im w\rvert)$ | §5.5–5.7 | **本文 §5.5 自证（不需要它）** |
| L–L 9 | Lemma 4.1：三个 Beta 积分恒等式 (4.2) | §5.4 | 否（初等但属外部输入，r/rw/a 同样引用） |
| L–L 10 | Lemma 7.1：$\tilde\Phi(\sigma+it)\ll(1+\lvert t\rvert)^{-6}$（(7.1)） | §2、§3、§5 | 可由 $C_c^\infty$ 的六次分部积分替代 |
| L–L 11 | Prop 7.4：泛函 $\ell_N$ 连续、与内围道无关、(7.15)(7.16) 精确范数 | §1.2 | 否 |
| L–L 12 | Lemma 7.2：模型积分与对角积分求值、termwise 反演 | §5.4（Fubini 的同一论证） | 可由本文 §5.4 的绝对收敛替代 |
| L–L 13 | Thm 7.1：对角情形 Bochner 表示 | §1.2（$v_w=U_H\psi$） | 否 |
| 初等 | 正交性 (2.1)：$\frac2{\varphi(N)}\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf1_{m\equiv n}-\mathbf1_{m\equiv-n}$；Mellin 反演 (2.7) | §3.2(iii)(ii) | 是（初等） |

**与 r/rw/a 的差别**：r/rw/a 用到的 L–L 8（$S_N$ 的亚纯结构）在本文件被 §5.5 的自证取代；L–L 12 被 §5.4 的绝对收敛论证取代。其余黑箱**一个不少**。

---

## 2. 第 0 块：矩阵元 = 双围道残差积分（Prop 3.3）

> 这是 r/rw/a §3.2 的命题。本节的唯一新内容是：**它的证明完全不使用支撑假设**，因此对任意一般 $(f,g)$ 原样可用。h5 §1.1 已指出这一点；本节给出可独立检查的完整证明（按 r/rw/a 的四步，补齐全部估计）。

**命题 2.1（支撑无关的矩阵元恒等式）** 设 $f,g\in C_c^\infty(0,\infty)$ **实值**（只要求紧支撑，不要求任何支撑位置）。则对任意 $\alpha<\sigma<\beta$，
$$\boxed{\ \langle T_Nv_g,v_f\rangle=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)\,E_N(s,z)\,ds\,dz\ }\tag{2.1}$$
（两条围道均竖直向上）。右端绝对收敛，且与 $\sigma\in(\alpha,\beta)$ 的选取无关。

**证明**（四步；与 r/rw/a Prop 3.3 同构，估计常数只依赖 $f,g,N$）。

**步骤 0（两个初等引理）**。(i) 实值检验函数给出共轭不变性：$\tilde\Phi_w(\bar s)=\overline{\tilde\Phi_w(s)}$，$\tilde V_w(\bar s)=\overline{\tilde V_w(s)}$，$\Psi_w(\bar s)=\overline{\Psi_w(s)}$。(ii) 围道反向 = 共轭：对在 $(\sigma)$ 邻域连续、反常积分收敛的 $F$，$\int_{(\sigma)}F(\bar w)dw=\int_{(\sigma)}F(z)dz$（参数化 $w=\sigma+it$，$t\mapsto-t$）。两者都是直接计算（r/rw/a Lemma 3.1–3.2）。

**步骤 1（Riesz 向量的 Bochner 表示）**。由 $\ell_w(h)=\langle h,v_w\rangle$ 与再生性（L–L 3）$h(s)=\langle h,k_s\rangle$，
$$\ell_w(h)=\frac1{2\pi i}\int_{(\sigma_w)}\Psi_w(s)\langle h,k_s\rangle ds=\Big\langle h,\ \frac1{2\pi i}\int_{(\sigma_w)}\overline{\Psi_w(s)}\,k_s\,ds\Big\rangle,$$
交换合法：$\lvert\langle h,k_s\rangle\rvert\le\lVert h\rVert\lVert k_s\rVert$，$\lVert k_s\rVert^2\le1/(8d_N(s))$ 在 $(\sigma_w)$ 上有正下界；$\lvert\Psi_w(s)\rvert\ll_w(1+\lvert\Im s\rvert)^{-6}$（L–L 10；亦可由 $V_w\in C_c^\infty$ 的六次分部积分直接得到）。故
$$v_w=\frac1{2\pi i}\int_{(\sigma_w)}\overline{\Psi_w(s)}\,k_s\,ds .\tag{2.2}$$

**步骤 2（展开矩阵元）**。内积对第一变量线性、对第二变量共轭线性：
$$\langle T_Nv_g,v_f\rangle=\frac1{2\pi i}\int_{(\sigma_g)}\overline{\Psi_g(w)}\,\langle T_Nk_w,v_f\rangle dw,\qquad
\langle T_Nk_w,v_f\rangle=\frac1{2\pi i}\int_{(\sigma_f)}\Psi_f(s)\,\langle T_Nk_w,k_s\rangle ds .$$
由再生核表示（L–L 3 的证明）
$$\langle T_Nk_w,k_s\rangle=\frac{E_N(s,\bar w)}{(1+s)(1+\bar w)} .\tag{2.3}$$
故
$$\langle T_Nv_g,v_f\rangle=\frac1{(2\pi i)^2}\int_{(\sigma_g)}\int_{(\sigma_f)}\overline{\Psi_g(w)}\,\Psi_f(s)\,\frac{E_N(s,\bar w)}{(1+s)(1+\bar w)}\,ds\,dw .\tag{2.4}$$

**步骤 3（绝对收敛与 Fubini）**。在 $s\in(\sigma_f)$、$w\in(\sigma_g)$ 上 $d_N\ge c>0$，由 L–L 3 的 (5.8) 得 $\lvert E_N(s,\bar w)\rvert\le C_N(1+\lvert s\rvert)(1+\lvert w\rvert)$；又 $\lvert\Psi_f(s)\rvert\le C_f(1+\lvert\Im s\rvert)^{-5}$（含因子 $1+s$），$\lvert\Psi_g(w)\rvert$ 同理。于是 (2.4) 的被积函数被 $C(1+\lvert\Im s\rvert)^{-4}(1+\lvert\Im w\rvert)^{-4}$ 控制，在 $\mathbb R^2$ 上可积；两次交换与 Fubini 均合法。

**步骤 4（把第二变量从 $\bar w$ 换成 $z$）**。固定 $s$，取 $F(w)=\overline{\Psi_g(w)}E_N(s,\bar w)/(1+\bar w)$。由步骤 0，$F(\bar z)=\overline{\Psi_g(\bar z)}E_N(s,z)/(1+z)=\Psi_g(z)E_N(s,z)/(1+z)$。用步骤 0(ii)：
$$\int_{(\sigma_g)}\overline{\Psi_g(w)}\frac{E_N(s,\bar w)}{1+\bar w}dw=\int_{(\sigma_g)}\Psi_g(z)\frac{E_N(s,z)}{1+z}dz .$$
代回 (2.4)，取 $\sigma_f=\sigma_g=\sigma$（两围道可独立移动，且 $E_N$ 在 $\Omega$ 全纯 ⇒ 移动时不跨极点），再用 $\Psi_f=(1+s)N^s\tilde\Phi_f$、$\Psi_g=(1+z)N^z\tilde\Phi_g$ 消去分母，即 (2.1)。$\square$

**注 2.2**（本步用到的假设清单）：$f,g$ 实值（步骤 0 的共轭）、$f,g\in C_c^\infty$（$\tilde\Phi$ 的六阶衰减、$V_w$ 实值）、$E_N$ 在 $\Omega$ 上全纯（L–L 6+7，后者用 GRH）、L–L 3 的核表示与 (5.8)。**没有一处用到 $f,g$ 的支撑位置、不用 $b_f+b_g\le2$、不用 $g\equiv1$**。

---

## 3. 第 1 块：P 项——全部同余原子类（含 $\ell\ge2$）

由 (2.1) 与 $E_N=P_N-D_N-K_N$，记
$$\Theta_X=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)X_N\,ds\,dz\quad(X\in\{P,D,K\}),$$
则
$$\langle T_Nv_g,v_f\rangle=\Theta_P-\Theta_D-\Theta_K .\tag{3.1}$$
本节证 $\Theta_P$ 的显式公式。以下始终 $0<\sigma\le1/9$。

### 3.1 $g_\chi$ 在 $\Re s>0$ 的全纯性（GRH 的第一处使用）

**引理 3.1** 设 (H4)。则每个 $\chi\in X_N^-$ 的 $g_\chi(s)=\frac{L'}L(\frac12+s,\chi)$ 在 $\Re s>0$ 全纯。

**证明**（L–L Prop 3.2 的证明，L833–839）：设 $\chi_*$ 是诱导 $\chi$ 的本原特征，导子 $d_\chi\mid N$，$u=\frac12+s$。则 $L(u,\chi)=L(u,\chi_*)\prod_{p\mid N,p\nmid d_\chi}(1-\chi_*(p)p^{-u})$。$\chi$ 为奇 ⇒ $\chi_*\ne\chi_0$ ⇒ $L(u,\chi_*)$ 整。$L'/L(u,\chi)$ 的极点只能来自：(1) $L(u,\chi_*)$ 的零点：非平凡零点 $\Re u=\frac12$（GRH）⇒ $\Re s=0$；平凡零点 $\Re u\le0$ ⇒ $\Re s\le-\frac12$。(2) Euler 因子的零点 $p^u=\chi_*(p)$：因 $\lvert p^u\rvert=p^{\Re u}$、$\lvert\chi_*\rvert\in\{0,1\}$，只有 $\chi_*(p)=0$（因子为 $1$，不产生零点）或 $\chi_*(p)=1,\Re u=0$ ⇒ $\Re s=-\frac12$。故极点全在 $\Re s\le0$，$g_\chi$ 在 $\Re s>0$ 全纯。$\square$

### 3.2 P 项求值

**引理 3.2（一般 $(f,g)$ 的 P 项）** 设 (H1)–(H4)。记 $L_+=\lceil b_g-a_f\rceil-1$，$L_-=\lceil b_f+b_g\rceil-1$（非负整数；见 §3.4）。则
$$\boxed{\ \Theta_P=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)\,f\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)\,g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)\,g\Big(\frac{\ell N-m}{N}\Big)\Big]\ }\tag{3.2}$$
（约定：$g(x)=0$ 对 $x\le0$，$\Lambda(0)=0$）。

**证明**。

**(i) 两条围道移到 $\Re s=\Re z=1$，不跨极点，无留数。** 由引理 3.1，每个 $g_\chi$ 在 $0<\Re s<1$ 内无极点（极点都在 $\Re s\le0$，位于 $(\sigma)$ 的左侧），故 $(\sigma)\to(1)$ 不跨极点。水平边 $s=x\pm iT$（$\sigma\le x\le1$，$T\to\infty$）上
$$\lvert N^s\tilde\Phi_f(s)g_\chi(s)\rvert\le N\,C_f(1+T)^{-6}\,C\log^2N(T+2)\to0$$
（L–L 10 的 (7.1) + L–L 5 的 (3.9)——**GRH 的第二处使用：一致竖直界**）。先移 $s$ 再移 $z$，两次都无极点跨过、水平项消失（另一变量的被积函数在 $(\sigma)$ 上可积）。于是
$$\Theta_P=\frac2{\varphi(N)}\sum_{\chi\in X_N^-}\frac1{(2\pi i)^2}\int_{(1)}\int_{(1)}N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)g_\chi(s)g_{\bar\chi}(z)\,ds\,dz .\tag{3.3}$$

> **GRH 在恒等式中的唯一解析作用**：若某个 $\rho$ 满足 $\Re\rho=\frac12+\delta>0$，则 $g_\chi$ 在 $s_0=\rho-\frac12$（$\Re s_0=\delta$）有极点，移动围道会拾取留数 $\frac1{2\pi i}\oint_{s_0}N^s\tilde\Phi_f(s)g_\chi(s)ds\cdot\overline{(\cdots)}$，右端就多出例外零点求和。**这是恒等式"条件性"的唯一来源（解析侧）。**

**(ii) 在 $\Re s=\Re z=1$ 展开对数导数并做 Mellin 反演。** $\chi$ 是模 $N$ 特征（非单位处取 $0$），故在 $\Re s>1/2$
$$g_\chi(s)=-\sum_{\substack{m\ge1\\(m,N)=1}}\frac{\Lambda(m)\chi(m)}{m^{1/2+s}}\qquad(\text{在 }\Re s=1\text{ 绝对收敛}),\tag{3.4}$$
由 (7.1) 的六阶衰减可逐项 Mellin 反演。对 $n\ge1$：
$$\frac1{2\pi i}\int_{(1)}N^s\tilde\Phi_f(s)n^{-s}ds=n^{-1/2}\cdot\frac1{2\pi i}\int_{(1)}\tilde\Phi_f(s)\Big(\frac Nn\Big)^s ds=n^{-1/2}\Phi_f\Big(\frac nN\Big)=\frac1{\sqrt N}f\Big(\frac nN\Big).\tag{3.5}$$
（最后一步：Mellin 反演 L–L (2.7)，取 $x=n/N$；用 $\Phi_f=\sqrt u f$。）于是
$$\frac1{2\pi i}\int_{(1)}N^s\tilde\Phi_f(s)g_\chi(s)ds=-\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)\chi(m)\frac1{\sqrt N}f\Big(\frac mN\Big)=:-P_\chi^f,$$
同理 $z$-积分为 $-\overline{P_\chi^g}$。代回 (3.3)，两个负号相消：
$$\Theta_P=\frac2{\varphi(N)}\sum_{\chi\in X_N^-}P_\chi^f\,\overline{P_\chi^g}
=\frac1N\sum_{\substack{m,n\ge1\\(mn,N)=1}}\Lambda(m)\Lambda(n)f\Big(\frac mN\Big)g\Big(\frac nN\Big)\Big(\mathbf1_{m\equiv n}-\mathbf1_{m\equiv-n}\Big).\tag{3.6}$$

**(iii) 正交性。** 由 L–L (2.1)（L234–237）：对 $(mn,N)=1$，
$$\frac2{\varphi(N)}\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf1_{m\equiv n\,(N)}-\mathbf1_{m\equiv-n\,(N)} .\tag{3.7}$$
（$X_N^-$ 对复共轭封闭、右端实，故 $\chi(m)\overline{\chi(n)}$ 与 $\chi(m)\chi(n)$ 给同一右端。）"在非单位处 $\chi=0$"已吸收了 $(mn,N)=1$ 的限制。

**(iv) 支撑计数（本节唯一需要重算的地方）。** 由 (H2)(H3)：
$$f(m/N)\ne0\Rightarrow m\in(a_fN,b_fN),\qquad g(n/N)\ne0\Rightarrow n\in(a_gN,b_gN).\tag{3.8}$$
**$+$ 类（$m\equiv n$）：** 此时 $n-m=kN$，$k\in\mathbb Z$。因 $n/N>a_g>b_f>m/N$ 得 $n>m$，故 $k=\ell\ge1$，即 $n=m+\ell N$。由 (3.8)，$\ell$ 必须满足
$$a_gN<m+\ell N<b_gN\ \Longleftrightarrow\ a_g-\frac mN<\ell<b_g-\frac mN ,$$
对某个 $m\in(a_fN,b_fN)$ 成立。对固定的 $\ell\ge1$，该项对一切 $m$ 求和后可能非零，等价于 $\ell\in(a_g-b_f,\ b_g-a_f)$（开区间；端点因 (3.8) 的严格性不可取）。故 $+$ 类的精确范围是
$$\ell\in\mathbb Z\cap(a_g-b_f,\ b_g-a_f),\qquad\text{上界 }L_+^{\rm sat}=\lceil b_g-a_f\rceil-1,\ \text{下界 } \lfloor a_g-b_f\rfloor+1\ (\ge1).\tag{3.9}$$
**$-$ 类（$m\equiv-n$）：** 此时 $m+n=kN$，$k=\ell\ge1$（$m,n>0$），即 $n=\ell N-m$。由 (3.8)：
$$\ell\in\mathbb Z\cap(a_f+a_g,\ b_f+b_g),\qquad\text{上界 }L_-^{\rm sat}=\lceil b_f+b_g\rceil-1,\ \text{下界 }\lfloor a_f+a_g\rfloor+1\ (\ge1).\tag{3.10}$$
**配对与符号**：每一对 $(m,n)$ 只属于两类之一（$m\equiv n$ 或 $m\equiv-n$；$m\not\equiv n$ 因 $n\ne m$），$+$ 类取 $+$、$-$ 类取 $-$（(3.6)）。又 $(n,N)=(m,N)$（因 $n\equiv\pm m$），故 $(mn,N)=1\iff(m,N)=1$。

把 (3.9)(3.10) 代回 (3.6)，把 $n$ 用 $\ell,m$ 表出并交换求和次序（有限和，绝对收敛）：
$$\Theta_P=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)f\Big(\frac mN\Big)\Big[\sum_{\ell\in\mathbb Z\cap(a_g-b_f,b_g-a_f)}\Lambda(m+\ell N)g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell\in\mathbb Z\cap(a_f+a_g,b_f+b_g)}\Lambda(\ell N-m)g\Big(\frac{\ell N-m}{N}\Big)\Big].\tag{3.11}$$
最后把两个精确范围放宽成 $\ell=1,\dots,L_+$ 与 $\ell=1,\dots,L_-$，其中 $L_+=\lceil b_g-a_f\rceil-1$、$L_-=\lceil b_f+b_g\rceil-1$：**放宽是合法的**，因为对范围外的 $\ell$ 有 $g(\cdot)\equiv0$（理由见 §3.4）。于是 (3.11) 即 (3.2)。$\square$

### 3.3 与 r/rw/a / s/d 的退化关系

* 若 $b_f+b_g\le2$：则 $L_-=\lceil b_f+b_g\rceil-1=1$；又 $b_g-a_f<b_g\le2$（$a_f>0$）故 $L_+\le1$，通常 $=1$。于是 (3.2) 退化为
$$\Theta_P=\frac1N\sum_{(m,N)=1}\Lambda(m)f\Big(\frac mN\Big)\Big[\Lambda(m+N)g\Big(1+\frac mN\Big)-\Lambda(N-m)g\Big(1-\frac mN\Big)\Big],$$
这正是 r/rw/a Lemma 4.2 的 (4.8)（记 $f(m/N)=b(m)$，$g(1\pm m/N)$）与 s/d §1 第 3 行的公式。
* 若再加 $g\equiv1$ 于 $[9/10,11/10]$ 且 $b_f\le1/10$（Hexagon 的刚性几何），则 $g(1\pm m/N)=1$，得 $\Theta_P=-B_N(b)/N$（r/rw/a Lemma 4.2(iv)）。
* **本引理的关键**：$m$ 的求和范围**不变**（始终是 $\mathrm{supp}\,f$ 对应的 $m\in(a_fN,b_fN)$）；扩大 $b_g$ 只是增加**有限个位移类 $\ell$**。这就是为什么 $b_f+b_g\to\infty$ 不会引发任何"级数不收敛"。

### 3.4 范围是"饱和"的（不是人为截断）

设 $\ell>L_+$，即 $\ell\ge\lceil b_g-a_f\rceil>b_g-a_f$。对 $m/N>a_f$ 有 $(m+\ell N)/N=m/N+\ell>a_f+(b_g-a_f)=b_g$，故 $g((m+\ell N)/N)=0$。同理若 $\ell< a_g-b_f$ 则 $(m+\ell N)/N<m/N+\ell<b_f+(a_g-b_f)=a_g$，$g=0$。$-$ 类同理（$(\ell N-m)/N=\ell-m/N$：若 $\ell>b_f+b_g$ 则 $\ell-m/N>\ell-b_f>b_g$；若 $\ell<a_f+a_g$ 则 $\ell-m/N<\ell-a_f<a_g$）。**所以 (3.2) 的两个上界可以把"$g$ 的支撑"完全交给 $g$ 本身去截断，写成统一上界的有限和；数值实现用 (3.9)(3.10) 的精确开区间判据更省。**

数值核对（§9 C1/C2）：在 $N=194$ 与 $N=30030$ 上，双和 (3.6) 与显式 $\ell$-和 (3.2) 相对差 $\le1.3\times10^{-15}$；把 $\ell$ 上界放宽 $4$ 后结果**逐位不变**（饱和性）；$\ell=1,2$ 两类的贡献分别为 $O(10^{-2})$，$\ell=3,4$ 恒为 $0$。

---

## 4. 第 2 块：D 项——确切条件（不用 GRH）

**引理 4.1** 设 $f,g$ 如 (H2)。则
$$\boxed{\ \Theta_D=\frac1N\sum_{\substack{n\ge1\\(n,N)=1}}\Lambda^2(n)\,f\Big(\frac nN\Big)\,g\Big(\frac nN\Big)\ }\tag{4.1}$$
并且
$$\Theta_D=0\iff f\Big(\frac nN\Big)g\Big(\frac nN\Big)=0\ \ \text{对一切 } n\ge1,\ (n,N)=1,\ \Lambda(n)\ne0 .\tag{4.2}$$
特别地，若 $b_f<a_g$（(H3)），则 $\Theta_D=0$。$\Theta_D$ 的求值与 GRH、$b_f+b_g$ 均无关。

**证明**。$D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w}$ 在 $\Re w>0$ 绝对收敛（L–L 8 前半，无条件）。在 $(\sigma)\times(\sigma)$ 上 $\Re(s+z)=2\sigma>0$。用 (3.5) 型的 Mellin 反演（每个变量一次）并交换（绝对收敛：$\sum\Lambda^2(n)n^{-1-2\sigma}<\infty$，$\tilde\Phi$ 在竖线上可积）：
$$\Theta_D=\frac1{(2\pi i)^2}\iint N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n^{1+s+z}}dsdz=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}\,\Phi_f\Big(\frac nN\Big)\Phi_g\Big(\frac nN\Big)=\frac1N\sum_{(n,N)=1}\Lambda^2(n)f\Big(\frac nN\Big)g\Big(\frac nN\Big),$$
最后一步用 $\Phi_f(n/N)\Phi_g(n/N)=\frac nN f(n/N)g(n/N)$。$f,g$ 连续 ⇒ (4.2)。在 (H3) 下两支撑不交 ⇒ 对一切 $u$ 有 $f(u)g(u)=0$ ⇒ $\Theta_D=0$。$\square$

**注 4.2**（"确切条件"要多细）：严格地说 $\Theta_D$ 是**离散**和，(4.2) 是它的精确条件。若两支撑相交但交区内没有形如 $n/N$（$(n,N)=1$，$n$ 为素数幂）的点，则 $\Theta_D$ 仍可能为零（测度意义上的相交不等于离散和为零）。实用上把 $b_f<a_g$ 当条件是足够的、也是 RIG 需要的；若真要让支撑相交，$\Theta_D$ 不是解析困难，而是**一个显式整数和**（可精确计算），这是 r/rw/a Lemma 4.3 注解的推广。

---

## 5. 第 3 块：K 项——有限模型项和（$J(k)$ 对 $k\ge2$ 非零）

### 5.1 $J$ 的定义与支撑

定义（三项分别记 $C_{fg},C_{gf},J_0$）
$$J(y)=\int_0^\infty\Big[f(u)g(u+y)+g(u)f(u+y)-f(u)g(y-u)\Big]du .\tag{5.1}$$

**引理 5.1（$J$ 的支撑）** 设 (H2)(H3)。则 $J\in C_c^\infty(\mathbb R)$，
$$\mathrm{supp}\,J\subset(a_g-b_f,\ b_f+b_g)\subset(0,\infty),\tag{5.2}$$
且对 $y>0$
$$J(y)=\int_0^\infty f(u)\big[g(u+y)-g(y-u)\big]du .\tag{5.3}$$

**证明**。三项的支撑条件分别是
$$C_{fg}(y)\ne0\Rightarrow \exists u\in(a_f,b_f):\ u+y\in(a_g,b_g)\Rightarrow y\in(a_g-b_f,\,b_g-a_f);$$
$$C_{gf}(y)\ne0\Rightarrow \exists u\in(a_g,b_g):\ u+y\in(a_f,b_f)\Rightarrow y\in(a_f-b_g,\,b_f-a_g)\subset(-\infty,0);$$
$$J_0(y)\ne0\Rightarrow \exists u\in(a_f,b_f):\ y-u\in(a_g,b_g)\Rightarrow y\in(a_f+a_g,\,b_f+b_g).$$
三者取并：下端点 $\min(a_g-b_f,\ a_f-b_g,\ a_f+a_g)=a_g-b_f$（因 $a_g>b_f$；$a_f-b_g<0<a_g-b_f$）；上端点 $\max(b_g-a_f,\ b_f-a_g,\ b_f+b_g)=b_f+b_g$（因 $b_f>-a_f$ 给出 $b_g-a_f<b_f+b_g$）。光滑性由 $f,g$ 光滑、紧支撑、积分限有限得。$y>0$ 时 $C_{gf}\equiv0$，故 (5.3)。$\square$

**注**：(H3) 在这里用了两次：$a_g-b_f>0$（$J$ 的支撑远离 $0$，这是 $w=1$ 极点可去与 $\tilde J$ 整函数性的关键）与 $C_{gf}(y)\equiv0$（$y>0$ 时只剩两项）。

### 5.2 $\int J=0$：无条件成立（$w=1$ 极点可去的根源）

**引理 5.2（零矩，独立证明；比 h5 的陈述更强）** 设 $f,g\in L^1(0,\infty)$（**不要求支撑分离、不要求光滑、不要求 $b_f+b_g$ 任何条件、不用 GRH**）。则 (5.1) 对几乎所有 $y\in\mathbb R$ 绝对收敛，且
$$\boxed{\ \int_0^\infty J(y)\,dy=0\ },\qquad\text{即}\qquad \tilde J(1)=\int_0^\infty J(y)y^{1-1}dy=0 .\tag{5.4}$$

**证明**。三项分别用 Fubini（三重积分在 $\mathrm{supp}\,f\times\mathrm{supp}\,g$ 上绝对收敛）：
$$\int_0^\infty C_{fg}(y)dy=\int_0^\infty\!\!\int_0^\infty f(u)g(u+y)dudy\overset{v=u+y}{=}\iint_{0<u<v}f(u)g(v)dudv=:I_<,$$
$$\int_0^\infty C_{gf}(y)dy=\int_0^\infty\!\!\int_0^\infty g(u)f(u+y)dudy\overset{v=u+y}{=}\iint_{0<u<v}g(u)f(v)dudv=:I_>,$$
$$\int_0^\infty J_0(y)dy=\int_0^\infty\!\!\int_0^y f(u)g(y-u)dudy\overset{w=y-u}{=}\iint_{u,w>0}f(u)g(w)dudw=\Big(\int f\Big)\Big(\int g\Big)=I_<+I_>$$
（对角集 $\{u=v\}$ 是零测集；$u,v>0$ 由支撑自动）。三式相加得 $\int J=I_<+I_>-(I_<+I_>)=0$。$\square$

**注 5.3**：r/rw/a Lemma 4.4.3 的证明在 (H3) 下先断言 $C_{gf}\equiv0$ 于 $(0,\infty)$、$\int C_{fg}=\iint_{v>u}fg=(\int f)(\int g)$，再"相减得 0"——那是引理 5.2 的特例读法。**引理 5.2 的普适性（含支撑相交）说明 $w=1$ 极点可去与支撑假设无关**。s/d §1 的"$\tilde J(1)=\int J$ 恒成立"判断正确，本节给出完整证明。数值核对 C4：$\int J$ 在支撑分离时到 $5\times10^{-19}$、在支撑相交时到 $1.8\times10^{-14}$（求积误差）。

### 5.3 $\tilde J$ 的整函数性与六阶衰减

**引理 5.4** 设 (H2)(H3)，$\tilde J(w)=\int_0^\infty J(y)y^{w-1}dy$。则 $\tilde J$ 是 $w$ 的整函数，且对任意固定 $c_1<c_2$ 存在 $C_J=C_J(f,g,c_1,c_2)$ 使得在竖条 $\{c_1\le\Re w\le c_2\}$ 上
$$\lvert\tilde J(w)\rvert\le C_J(1+\lvert\Im w\rvert)^{-6}.\tag{5.5}$$
特别地，(5.5) 在 $\{2\sigma\le\Re w\le3/2\}$ 上成立（该条带内 $\Re w\ge2\sigma>0$，故 $\prod_{j=0}^5(w+j)$ 无零点）。

**证明**。由 (5.2)，$J$ 光滑紧支撑于 $(a_g-b_f,b_f+b_g)\subset(0,\infty)$，故 $\tilde J(w)=\int J(y)e^{(w-1)\log y}dy$ 是整函数。六次分部积分（边界项因 $J$ 在支撑端点处平坦而消失）：
$$\tilde J(w)=\frac{(-1)^6}{w(w+1)\cdots(w+5)}\int J^{(6)}(y)\,y^{w+5}dy .$$
在 $c_1\le\Re w\le c_2$、$y\in(\min\mathrm{supp}J,\max\mathrm{supp}J)$ 上 $\lvert y^{w+5}\rvert\le C'$，且 $\prod_{j=0}^5\lvert w+j\rvert\ge c(1+\lvert\Im w\rvert)^6$（条带内 $\Re w+j$ 有正下界），即 (5.5)。$\square$

### 5.4 Mellin 归约：$\Theta_K$ 化为单一 $w$-围道

**引理 5.5** 设 (H1)–(H3)。对 $0<\sigma\le1/9$：
$$\tilde J(w)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(w-s)\,K_-(s,w-s)\,ds\qquad(\Re w=2\sigma),\tag{5.6}$$
从而
$$\Theta_K=\frac1{2\pi i}\int_{(2\sigma)}S_N(w)\tilde J(w)\,dw .\tag{5.7}$$

**证明**。**第一步（$J(y)$ 的双围道表示）**。对固定 $y>0$ 用 Mellin 反演（$\Phi_f=\sqrt u f$）
$$f(u)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)u^{-1/2-s}ds,\qquad g(v)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_g(z)v^{-1/2-z}dz .$$
代入 (5.1) 的三项，内层 $u$-积分给出 L–L 9 的三个 Beta 恒等式（$\Re s,\Re z<1/2$、$\Re(s+z)>0$ 在 $\sigma\le1/9$ 全满足）：
$$\int_0^\infty u^{-1/2-s}(u+y)^{-1/2-z}du=y^{-(s+z)}B(1/2-s,s+z),\tag{5.8a}$$
$$\int_0^\infty u^{-1/2-z}(u+y)^{-1/2-s}du=y^{-(s+z)}B(1/2-z,s+z),\tag{5.8b}$$
$$\int_0^y u^{-1/2-s}(y-u)^{-1/2-z}du=y^{-(s+z)}B(1/2-s,1/2-z).\tag{5.8c}$$
三项恰好给出 $K_-$ 的三项（符号 $+,+,-$）。三次交换（两个围道积分与 $u$-积分）由 $\tilde\Phi$ 的六阶衰减 (L–L 10) 与 Beta 有界（L–L 9 的 (4.3)）绝对收敛。于是
$$J(y)=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(z)\,y^{-(s+z)}\,K_-(s,z)\,ds\,dz\qquad(\forall y>0).\tag{5.9}$$

**第二步（$w=s+z$ 的换元与"Mellin 表示的像唯一"）**。取 $\Re w=2\sigma$。对每个 $s\in(\sigma)$，令 $z=w-s$ 则 $\Re z=\sigma$；把 (5.9) 中对 $(s,z)$ 的双重竖线积分按 $w=s+z$ 重组：
$$J(y)=\frac1{2\pi i}\int_{(2\sigma)}\Big[\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(w-s)K_-(s,w-s)ds\Big]y^{-w}dw .$$
（$z\mapsto w-s$ 保持虚部方向；$\frac{dz\,ds}{(2\pi i)^2}=\frac{dw\,ds}{(2\pi i)^2}$；绝对收敛由 L–L 10 与 (4.3) 保证，Fubini 合法。）记方括号内的函数为 $G(w)$。另一方面，$\tilde J$ 整函数且满足 (5.5)（特别地在竖线 $(2\sigma)$ 上六阶衰减），故 Mellin 反演给出
$$J(y)=\frac1{2\pi i}\int_{(2\sigma)}\tilde J(w)y^{-w}dw\qquad(\forall y>0).$$
**两步给出同一函数 $J$ 的两个 Mellin 表示**。作变量替换 $y=e^{-\tau}$，把两者都化为 $\tau$ 的 Fourier 积分：$\frac1{2\pi}\int_{\mathbb R}G(2\sigma+it)e^{2\sigma\tau}e^{i\tau t}dt$ 与 $\frac1{2\pi}\int_{\mathbb R}\tilde J(2\sigma+it)e^{2\sigma\tau}e^{i\tau t}dt$。两式对一切 $\tau\in\mathbb R$ 相等，由 Fourier 变换的单射性得 $G(2\sigma+it)=\tilde J(2\sigma+it)$ 对一切 $t$，即 (5.6)。

**第三步（(5.7)）**。把 $K_N=N^{-s-z}S_N(s+z)K_-$ 代入 $\Theta_K$ 的 (2.1) 形式：
$$\Theta_K=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(z)\,S_N(s+z)\,K_-(s,z)\,ds\,dz .$$
绝对收敛：$\lvert S_N(w)\rvert\ll(1+\lvert\Im w\rvert)$（L–L 8 的 (4.6)）、$\lvert K_-\rvert$ 有界（L–L 9 的 (4.3)）、$\tilde\Phi$ 六阶衰减。按 $w=s+z$ 重组（Fubini，同第二步）即得 (5.7)（方括号内恰是 (5.6) 的右端）。$\square$

**注 5.6**：引理 5.5 的 (5.6) 只在 $\Re w=2\sigma<1$ 上建立（三 Beta 恒等式要求 $\Re s,\Re z<1/2$）；但 $\tilde J$ **是整函数**（引理 5.4），所以 (5.6) 只是"在低条带上给出 $\tilde J$"的一种表示——后面移到 $\Re w=3/2$ 时用的是 $\tilde J$ 的**定义**（$\int J(y)y^{w-1}$）而非 (5.6)。这是 s/d §1 提醒的"$S(N)J(1)$ 不是留数"的技术根源：**$k=1$ 项来自 $\Re w=3/2$ 上的 Dirichlet 级数展开，而不来自 $w=1$ 的留数**。

### 5.5 $S_N(w)$ 的 Euler 乘积与极点结构（自证；顺带更正 h5 §1.4(c)）

**引理 5.7** 设 $N$ 偶，$S(kN)=2C_2\prod_{p\mid kN,\,p>2}\frac{p-1}{p-2}$（Goldbach 奇异级数，$kN$ 偶）。则对 $\Re w>1$
$$S_N(w):=\sum_{k\ge1}\frac{S(kN)}{k^{w}}=S(N)\,\zeta(w)\,P_N(w),\qquad P_N(w)=\prod_{\substack{p>2\\p\nmid N}}\Big(1+\frac{p^{-w}}{p-2}\Big).\tag{5.10}$$
右端给出 $S_N$ 到 $\Re w>0$ 的亚纯延拓；在 $\Re w>0$ 内**唯一极点**是 $w=1$ 的**单极点**，留数
$$\operatorname*{Res}_{w=1}S_N(w)=S(N)P_N(1)=N/\varphi(N).\tag{5.11}$$
此外 $\lvert S_N(w)\rvert\ll\frac N{\varphi(N)}(1+\lvert\Im w\rvert)$ 在紧竖条上成立，且级数在 $\Re w>1$ 绝对收敛。

**证明**（与 L–L Lemma 4.3 的结论一致；本文件独立给出 Euler 乘积的逐因子比较）。

*绝对收敛*：$\lvert S(kN)\rvert\le2C_2\prod_{p\mid kN}(1+\frac1{p-2})\ll_\varepsilon(kN)^{\varepsilon}$，故 $\sum_k\lvert S(kN)\rvert k^{-\Re w}<\infty$（$\Re w>1$）。

*Euler 乘积*：两边都是 Euler 乘积，逐素数比较局部因子。

- $p=2$（$2\mid N$，因 $N$ 偶）：$S(kN)$ 无 $2$-局部因子（$2C_2$ 的 $2$ 是常数），故左端局部和 $=\sum_{j\ge0}2^{-jw}=(1-2^{-w})^{-1}$；右端 $S(N)$ 无 $2$-因子、$\zeta$ 给 $(1-2^{-w})^{-1}$、$P_N$ 不含 $p=2$。相同。
- $p\mid N$，$p>2$：$S(kN)$ 的 $p$-因子恒为 $A_p:=(p-1)/(p-2)$，左端局部和 $=A_p\sum_{j\ge0}p^{-jw}=A_p(1-p^{-w})^{-1}$；右端 $S(N)$ 给 $A_p$、$\zeta$ 给 $(1-p^{-w})^{-1}$、$P_N$ 不含该 $p$。相同。
- $p\nmid N$，$p>2$：左端局部和 $=1+\sum_{j\ge1}A_p p^{-jw}=1+\frac{A_p p^{-w}}{1-p^{-w}}=\frac{1+(A_p-1)p^{-w}}{1-p^{-w}}$；右端 $\zeta$ 给 $(1-p^{-w})^{-1}$、$P_N$ 给 $1+\frac{p^{-w}}{p-2}=1+(A_p-1)p^{-w}$。相同（用 $A_p-1=\frac1{p-2}$）。

（若把 $2C_2=2\prod_{p>2}(1-c_p)$、$c_p=\frac1{(p-1)^2}$ 也吸收进 $p\nmid N$ 的局部因子，则正确的写法是
$$\prod_{p\nmid N,p>2}\Big[(1-c_p)+\frac{p}{(p-1)^2}p^{-w}\Big],$$
**而不是 h5 §1.4(c) 写的 $(1-c_p)+(A_p-2+2c_p)p^{-w}$**——后者的系数是 $\frac{p}{(p-1)^2}$ 的笔误。这个笔误不影响 h5 的结论：两种写法在 $\Re w>0$ 都不为零。）

*极点结构*：$P_N(w)=\prod_{p>2,p\nmid N}(1+\frac{p^{-w}}{p-2})$ 在 $\Re w>0$ 绝对收敛（$\sum_p p^{-\Re w-1}<\infty$）且**无零点**：某因子为零 $\iff p^{-w}=-(p-2)$，但 $\Re w>0$ 时 $\lvert p^{-w}\rvert=p^{-\Re w}<1\le p-2$（$p\ge3$），矛盾。故 $S_N$ 在 $\Re w>0$ 的极点只能来自 $\zeta(w)$，即 $w=1$ 单极点，留数 $=S(N)P_N(1)$。

*留数等于 $N/\varphi(N)$*：由 $S(N)=2C_2\prod_{p\mid N,p>2}A_p$、$2C_2=2\prod_{p>2}\frac{p(p-2)}{(p-1)^2}$、$1+\frac1{p(p-2)}=\frac{(p-1)^2}{p(p-2)}$，直接相乘：
$$S(N)P_N(1)=2\prod_{p>2}\frac{p(p-2)}{(p-1)^2}\cdot\prod_{p\mid N,p>2}\frac{p-1}{p-2}\cdot\prod_{p\nmid N,p>2}\frac{(p-1)^2}{p(p-2)}
=2\prod_{p\mid N,p>2}\frac{p}{p-1}=\prod_{p\mid N}\frac{p}{p-1}=\frac N{\varphi(N)},$$
最后一步用 $N$ 偶（$p=2$ 的因子 $\frac21$ 被前面的 $2$ 吸收）。$\square$

**注 5.8**：引理 5.7 说明 **s/d §1 的"$S(N)J(1)$ 不是留数"完全正确**：留数 $N/\varphi(N)$ 是 $\tilde J(1)=0$ 时被消掉的东西；$k=1$ 项 $S(N)J(1)$ 在（一般 $g$ 的）恒等式里出现，是因为它来自 $\Re w=3/2$ 上 Dirichlet 级数的展开，与 $w=1$ 的留数无关。这也消除了 h5/s/d 之间关于"$N/\varphi(N)$ 还是 $S(N)$"的表面矛盾：**留数是 $N/\varphi(N)$（且被消掉），级数项是 $S(kN)$**。数值核对 C8：$S(N)P_N(1)$ 与 $N/\varphi(N)$ 相对差 $3.8\times10^{-7}$（来自 $P_N(1)$ 的素数截断）；C5：$\sum_{k\le6\times10^4}S(kN)k^{-2}$ 与 $S(N)\zeta(2)P_N(2)$ 相对差 $\le1.35\times10^{-5}$（同样截断限制）；$w=1.5$ 时差 $3\times10^{-3}$，与 $\sum_{k>K}k^{-1.5}$ 的截断量级一致。

### 5.6 移 $w$-围道：唯一可能极点 $w=1$ 可去

**引理 5.9** 设 (H1)–(H3)。则 $S_N\tilde J$ 在 $\Re w>0$ 上全纯，且
$$\Theta_K=\frac1{2\pi i}\int_{(3/2)}S_N(w)\tilde J(w)\,dw .\tag{5.12}$$

**证明**。$S_N$ 在 $\Re w>0$ 内的唯一极点是 $w=1$（引理 5.7）；$\tilde J$ 整函数（引理 5.4）且 $\tilde J(1)=\int J=0$（引理 5.2）⇒ $S_N\tilde J$ 在 $w=1$ 的奇点可去（即使 $S_N$ 的留数 $N/\varphi(N)\ne0$，乘上 $\tilde J(w)=O(w-1)$ 后仍可去）。于是 $S_N\tilde J$ 在 $\Re w>0$ 全纯，可在矩形 $\{2\sigma\le\Re w\le3/2,\ \lvert\Im w\rvert\le T\}$ 上用 Cauchy 定理。水平边 $w=x\pm iT$（$2\sigma\le x\le3/2$）上
$$\lvert S_N(w)\tilde J(w)\rvert\ll\frac N{\varphi(N)}(1+T)\cdot C_J(1+T)^{-6}=O(T^{-5})\to0\quad(T\to\infty).$$
故 (5.12)。$\square$

**注 5.10**：**这就是"$w=1$ 极点可去"的全部内容**：它只要求 $\tilde J(1)=0$，而后者由引理 5.2 **无条件**成立。与 $J(1)$ 是否为 $0$ **无关**（$J(1)=0$ 是另一件事，在 r/rw/a 的刚性几何下成立，在一般 $(f,g)$ 下不成立；它影响的是 $k=1$ 的级数项，不是围道移动）。

### 5.7 展开 Dirichlet 级数、逐项 Mellin 反演

**引理 5.11** 设 (H1)–(H3)。则
$$\boxed{\ \Theta_K=\sum_{k=1}^{K_{\max}}S(kN)\,J(k)\ },\qquad K_{\max}=\lceil b_f+b_g\rceil-1,\qquad J(k)=\int_0^\infty f(u)\big[g(u+k)-g(k-u)\big]du .\tag{5.13}$$
（$J(k)=0$ 对一切整数 $k\ge\lceil b_f+b_g\rceil$。）

**证明**。在 $\Re w=3/2>1$ 上 $S_N(w)=\sum_{k\ge1}S(kN)k^{-w}$ 绝对收敛（引理 5.7）。由 $\lvert\tilde J\rvert\ll(1+\lvert\Im w\rvert)^{-6}$ 的一致绝对可积，可逐项积分：
$$\Theta_K=\sum_{k\ge1}S(kN)\cdot\frac1{2\pi i}\int_{(3/2)}\tilde J(w)k^{-w}dw=\sum_{k\ge1}S(kN)J(k),$$
最后一步是 Mellin 反演（$\tilde J$ 整函数 + (5.5) 的六阶衰减 ⇒ 反演在任意竖线成立，且 $J$ 光滑紧支撑）。最后由 (5.2)：$J(k)=0$ 对整数 $k\ge\lceil b_f+b_g\rceil$（因 $k>b_f+b_g\ge\max\mathrm{supp}J$）。故只剩 $k=1,\dots,\lceil b_f+b_g\rceil-1$。$\square$

### 5.8 $J(k)\ne0$ 对 $k\ge2$：显式反例与一般机制

**命题 5.12** 存在满足 (H2)(H3) 且 $b_f+b_g>2$ 的 $(f,g)$，使得 $J(2)\ne0$。**证明（构造）**：取 $f$ 非负光滑、$\mathrm{supp}f\subset(0.4,0.7)$，$g$ 非负光滑、$\mathrm{supp}g\subset(1.5,1.9)$。则 $b_f=0.7<a_g=1.5$，(H3) 成立；$b_f+b_g=2.6>2$，$K_{\max}=\lceil2.6\rceil-1=2$。由 (5.3)：
$$J(2)=\int f(u)\big[g(u+2)-g(2-u)\big]du .$$
$g(u+2)\ne0$ 要求 $u+2\in(1.5,1.9)$ 即 $u\in(-0.5,-0.1)$，与 $\mathrm{supp}f$ 不交 ⇒ 该项为 $0$；$g(2-u)\ne0$ 要求 $2-u\in(1.5,1.9)$ 即 $u\in(0.1,0.5)$，与 $(0.4,0.7)$ 交于 $(0.4,0.5)\ne\varnothing$ ⇒
$$J(2)=-\int_{0.4}^{0.5}f(u)g(2-u)du\ne0 .$$
（数值核对与它一致：§9 C4 的配置里 $b_f+b_g=2.8$、$J(1)=2.56\times10^{-3}\ne0$、$J(2)=-3.35\times10^{-3}\ne0$、$J(3)=J(4)=0$。）$\square$

**机制**：$J(k)$ 的支撑条件是 $k\in(a_g-b_f,\,b_f+b_g)$（引理 5.1）。**没有任何恒等式迫使 $J(k)=0$**；r/rw/a 的 $J(k\ge2)=0$ 纯粹是 $b_f+b_g\le1.3<2$ 的支撑后果，$J(1)=0$ 则是 $g\equiv1$ 在 $[9/10,11/10]$ 的刚性后果。所以一般 $(f,g)$ 下 $K$ 项是**真项**（h6 的"纯新项"测试把它单独验到 $1.2\times10^{-6}$）。

**数值证据**（§9 C4，两个配置）：

| 配置 | $b_f+b_g$ | $K_{\max}$ | $J(1)$ | $J(2)$ | $J(3)$ | $J(4)$ |
|---|---|---|---|---|---|---|
| $f:(0.03,0.20)$, $g:(0.30,2.60)$ | $2.8$ | $2$ | $2.560670\times10^{-3}$ | $-3.354555\times10^{-3}$ | $0$ | $0$ |
| $f:(0.03,0.20)$, $g:(1.20,2.70)$ | $2.9$ | $2$ | $0$（恰好） | $-5.874374\times10^{-4}$ | $0$ | $0$ |

第二行就是 h6 §3.2 的"纯新项"配置：$\ell=\pm2$ 与 $k=2$ 全在场，$J(1)=0$ 但 $J(2)\ne0$。

---

## 6. 主定理

### 6.1 陈述

**定理 6.1（一般 $(f,g)$ 矩阵元恒等式）** 设 (H1)–(H4)：$N$ 偶 $>e^{10}$，$\alpha=1/\log N$，$\beta=1/8$，$f,g\in C_c^\infty(0,\infty)$ **实值**，$0<a_f\le b_f<a_g\le b_g$，$\mathrm{GRH}(N)$。记
$$L_+:=\lceil b_g-a_f\rceil-1,\qquad L_-:=K_{\max}:=\lceil b_f+b_g\rceil-1,$$
$$J(k):=\int_0^\infty f(u)\big[g(u+k)-g(k-u)\big]du\qquad(k=1,\dots,K_{\max}),$$
$S(kN):=2C_2\prod_{p\mid kN,\,p>2}\frac{p-1}{p-2}$。则
$$\boxed{\ \langle T_Nv_g,v_f\rangle=\frac1N\sum_{\substack{m\ge1\\(m,N)=1}}\Lambda(m)\,f\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)\,g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)\,g\Big(\frac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_{\max}}S(kN)\,J(k)\ }\tag{6.1}$$
（约定 $g(x)=0$ 对 $x\le0$，$\Lambda(0)=0$；两端实值。$L_\pm$ 中"多算"的 $\ell$ 项恒为零，见 §3.4；精确的 $\ell$-范围是 (3.9)(3.10)。）

**证明**：由命题 2.1（(2.1)）与 (3.1)，$\langle T_Nv_g,v_f\rangle=\Theta_P-\Theta_D-\Theta_K$。引理 3.2 给 (3.2)，引理 4.1 在 (H3) 下给 $\Theta_D=0$，引理 5.11 给 (5.13)。合并即 (6.1)。$\square$

### 6.2 显式常数一览（"收敛性/截断"）

| 量 | 精确值/上界 | 依赖 | 数值量级 |
|---|---|---|---|
| $L_+$ | $\lceil b_g-a_f\rceil-1\le\lceil b_g\rceil-1$ | 只依赖 $\mathrm{supp}f,\mathrm{supp}g$ | $b_g=30.1$ 时 $30$ |
| $L_-$ | $\lceil b_f+b_g\rceil-1$ | 同上 | $b_f=0.2,b_g=30.1$ 时 $30$ |
| $K_{\max}$ | $\lceil b_f+b_g\rceil-1\le b_f+b_g$ | 同上 | 同上 |
| $+$ 类 $\ell$ 的最小值 | $\lfloor a_g-b_f\rfloor+1\ (\ge1)$ | | |
| $-$ 类 $\ell$ 的最小值 | $\lfloor a_f+a_g\rfloor+1\ (\ge1)$ | | |
| $m$ 的范围 | $m\in(a_fN,b_fN)\cap\mathbb Z$，$(m,N)=1$ | | $\le b_fN$ 项 |
| 原子总数 | $\le b_fN\,(L_++L_-)$ 个 $\Lambda$-项 | | |
| 模型项 | $K_{\max}$ 个一维积分 $J(k)$ | | |
| $\lvert\Theta_K\rvert$ | $\le\sum_{k\le K_{\max}}\lvert S(kN)\rvert\cdot 2\lVert f\rVert_1\lVert g\rVert_\infty$ | 初等 | |

**关键结论**：$L_\pm,K_{\max}$ **与 $N$ 无关**（只依赖两个测试函数的支撑端点）。所以 $b_g\to\infty$ **不会**产生无穷级数——这正是 h4 "盲区定理"（$u<2-c$）失效的原因：h4 的盲区是条件 $b_f+b_g\le2$（即把 $b_g$ 硬封在 $2-b_f$）的产物，不是恒等式的限制。

### 6.3 特例回归

1. **r/rw/a Theorem 4.7**：取 $b_f\le1/10$、$a_g\ge4/5$、$b_g\le6/5$、$g\equiv1$ 于 $[9/10,11/10]$。则 $b_f+b_g\le1.3$ ⇒ $K_{\max}=1$；$J(1)=\int f[g(1+u)-g(1-u)]du=0$（$g\equiv1$ 于 $1\pm u\in[9/10,11/10]$）；$L_+=L_-=1$；$g(1\pm m/N)=1$。于是 (6.1) 化为 $\langle T_Nv_g,v_f\rangle=-B_N(b)/N$。✓
2. **s/d 的一般 $g$ 版本**：同样 $b_f+b_g\le2$，但不要求 $g\equiv1$。则 (6.1) 化为
$$\langle T_Nv_g,v_f\rangle=\frac1N\sum_m\Lambda(m)b(m)\Big[\Lambda(N+m)g\Big(1+\frac mN\Big)-\Lambda(N-m)g\Big(1-\frac mN\Big)\Big]-S(N)J(1),$$
即 s/d §0 第 1 条。✓
3. **h5 §1.5**：一般 $(f,g)$，与 (6.1) 一致（差异只有 §0.2 的三处更正/加强）。✓

### 6.4 假设的锐性：哪些能去掉、哪些不能

| 假设 | 能否去掉 | 去掉后发生什么 |
|---|---|---|
| $b_f+b_g\le2$ | **可以**（本文件） | 无任何新困难；$K_{\max}$ 变大但仍有限 |
| $g\equiv1$ 于 $[9/10,11/10]$ | **可以** | $J(1)\ne0$，$K$ 项出现 $S(N)J(1)$；其余不变 |
| 实值 | 可去掉（改为带共轭的形式） | Riesz 向量的共轭结构变化。RIG 只用实值 |
| 光滑紧支撑 | 可弱化到 $C^{6+\varepsilon}$ | 需重做 (5.5) 的衰减与 Mellin 反演 |
| **支撑分离 $b_f<a_g$** | **不能**（在本文框架内） | 三处同时失效：(i) P 项出现对角类 $\ell=0$（$n=m$），须单独处理；(ii) $\Theta_D\ne0$（(4.1) 是一个显式整数和，不是解析困难）；(iii) $J$ 的支撑含 $0$ 附近 ⇒ $\tilde J$ 不再整 ⇒ $w=1$ 可去性与 (5.12) 需重做。**RIG 的族天然满足分离**（$f$ 窄居左、$g$ 宽居右），故不影响 |
| $\mathrm{GRH}(N)$ | **不能**（已知框架内） | P 项围道移动拾取例外零点留数 ⇒ 右端多出 $\sum_\rho$ 项（§3.2 注） |

---

## 7. 可计算性（给 RIG 的实现口径）

1. **$\Lambda$ 项**：$m$ 只需枚举 $(a_fN,b_fN)$ 中的素数幂（$\Lambda\ne0$）且 $(m,N)=1$；对每个 $m$ 枚举 $\ell=1..L_+$（$n=m+\ell N$）与 $\ell=1..L_-$（$n=\ell N-m$），用 (3.9)(3.10) 的开区间判据过滤（注意端点严格性）。
2. **$J(k)$**：一维积分（解析分区间或 Gauss 求积），$k=1..K_{\max}$；$J(k)=0$ 对 $k\ge\lceil b_f+b_g\rceil$。
3. **$S(kN)$**：$2C_2\prod_{p\mid kN,p>2}\frac{p-1}{p-2}$。**实现注意（factor-2 bug 的正确口径）**：必须**先剥离 $kN$ 的所有因子 $2$**，再对剩余的**全部奇素因子**（含 $>\sqrt{}$ 的尾部）做乘积，最后乘 $2C_2$。h5 的实现漏了尾部奇素因子（$30030$ 漏 $13$），使 $\mathfrak S$ 偏小 9%、$\delta_N$ 偏小 4.3%（$0.422441$ vs 正确 $0.4323102395875476$）。**恒等式的 $K$ 项系数与 $\delta_N$ 的 $\mathfrak S$ 是同一个函数**，所以同一 bug 会同时污染两者；h6 修好后 RHS 与 LHS 立刻一致到 $1.1\times10^{-7}$，这本身就是该口径的强证据。
4. **验收值（本项目）**：$\delta_N(30030)=0.4323102395875476$；六点基线 $\lVert T_N\rVert=0.62103/0.55377/0.37165/0.33817/0.28433/0.34845$。**这两组数与定理 6.1 的证明无关**（定理是精确恒等式，不含 $\delta_N$），它们只用于数值管线的一致性检查；本文件不在任何地方使用它们。

---

## 8. Li–Liu 黑箱与依赖图（哪些必须、哪些本文替掉）

Theorem 6.1 的依赖树（缩进表示层级）：

    Theorem 6.1
    ├── 命题2.1（矩阵元=双围道）── L-L 1, L-L 2, L-L 3, L-L 6+7, L-L 10[可自证], L-L 11, L-L 13
    ├── 引理3.1（g_chi 全纯）────── GRH(N) + L-L 4
    ├── 引理3.2（P 项）─────────── GRH(N) + L-L 5 + L-L 10 + 正交性(2.1)[初等] + Mellin 反演(2.7)[初等]
    ├── 引理4.1（D 项=0）───────── 无（只用 b_f<a_g）
    ├── 引理5.2（int J=0）──────── 无（Fubini；无条件）
    ├── 引理5.4（J~ 整+衰减）───── 无（分部积分）
    ├── 引理5.5（Mellin 归约）──── L-L 9（三 Beta 恒等式）+ L-L 10 + 引理5.7 的 |S_N| 界
    ├── 引理5.7（S_N 极点结构）─── 自证（Euler 乘积；替代 L-L 8）
    └── 引理5.11（Theta_K 有限和）─ 引理5.7 + 引理5.4 + Mellin 反演

**必须保留的黑箱**（若被质疑，本文件不能替它们背书）：L–L 1, 2, 3, 4, 5, 6, 7, 9, 11, 13。**本文替掉的**：L–L 8（用引理 5.7）、L–L 12（用引理 5.5 第二步的绝对收敛）、L–L 10（可由 $C_c^\infty$ 分部积分替代）。**不可去**：$\mathrm{GRH}(N)$。

---

## 9. 独立数值核对（rig1/checks.py）

**方法**：不构造 $T_N$、不调用项目管线。只用整数 $\Lambda$ 筛法、Gauss–Legendre 一维求积、Euler 乘积。**目的**：让没读过 h5 的人能机械复核 (3.2)(3.6)、$\Theta_D$、$J$ 的性质、$S_N$ 的 Euler 乘积、三 Beta 恒等式。

| # | 检查 | 结果 |
|---|---|---|
| C1 | $\Theta_P$ 的双和 (3.6) vs 显式 $\ell$-和 (3.2)，$f:(0.03,0.20)$、$g:(0.30,2.60)$ | $N=194$: $1.3765945006\times10^{-3}$ vs $1.3765945006\times10^{-3}$，**rel $3.2\times10^{-16}$**；$N=30030$: rel $1.3\times10^{-15}$ |
| C1' | 同，h6 的"纯新项"配置 $g:(1.20,2.70)$ | rel $3.6\times10^{-16}$；$\ell=+1,-1$ 项**精确为 0**，$\ell=+2,-2$ 为主 |
| C2 | 把 $\ell$ 上界放宽 $4$（超出 $L_\pm$）后结果是否变 | **逐位不变（差 0）** ⇒ 范围饱和，不是人为截断 |
| C2' | 按 $\ell$ 类分解 | $N=194$: $\ell=+1:+1.81e-2$，$\ell=+2:+1.03e-2$，$\ell=\pm3,\pm4:0$；$-$ 类 $\ell=-1:-1.48e-2$，$\ell=-2:-1.22e-2$。**$\ell\ge2$ 类确为非零新项** |
| C3 | $\Theta_D$（(4.1)）：支撑分离 | $=0$（精确）；支撑相交（$f:(0.30,0.80),g:(0.50,1.20)$）：$=4.0931\times10^{-2}\ne0$ |
| C4 | $\int_0^\infty J$：分离 / 相交 | $-4.9\times10^{-19}$ / $1.8\times10^{-14}$ ⇒ **无条件 0** |
| C4' | $J(k)$：$b_f+b_g=2.8$ | $J(1)=2.5607\times10^{-3}$，$J(2)=-3.3546\times10^{-3}$，$J(3)=J(4)=0$ |
| C5 | $\sum_{k\le6\times10^4}S(kN)k^{-w}$ vs $S(N)\zeta(w)P_N(w)$ | $w=2$：rel $\le1.35\times10^{-5}$（截断 $O(1/K)$）；$w=1.5$：$\sim3\times10^{-3}$（$O(K^{-0.5})$）；$N=6,194,30030$ 全过 |
| C6 | 三 Beta 恒等式 (5.8a–c)，复参数 | 两组参数；最佳组 rel $\le3.9\times10^{-8}$（另一组近收敛边界，见下） |
| C7 | (5.6) 的 Mellin 归约：$\tilde J(w)$ 直接 vs 双围道-Beta 表示 | $w=0.5$: rel $6.6\times10^{-4}$；$w=0.9+0.4i$: rel $1.7\times10^{-4}$（受 $\tilde\Phi_f$ 高频求积限制；该步严格性由绝对收敛+Fubini 给出，数值只作 sanity check） |
| C8 | 留数 $S(N)P_N(1)$ vs $N/\varphi(N)$ | $N=6,194,30030$：rel $3.8\times10^{-7}$（$P_N(1)$ 素数截断误差）|
| C0 | $\Lambda$ 筛、$S(6)$、$S(30030)$ 口径 | $\Lambda(2)=\log2$、$\Lambda(4)=\log2$、$\Lambda(6)=\Lambda(9)=0$ ✓；$S(6)=2.640647263387=4C_2$ ✓ |

> **C6 的诚实说明**：第二组参数取在 $\Re s,\Re z$ 接近 $1/2$ 的边界（为测收敛性），端点奇异使求积只有 $10^{-2}$–$10^{-3}$ 级；第一组（$\Re s=0.1,\Re z=0.2$）到 $4\times10^{-8}$。Beta 恒等式本身是初等事实（L–L 9 引用的就是它），数值只作 sanity check。
> **C7 的诚实说明**：$\tilde\Phi_f(s)=\int f(u)u^{s-1/2}du$ 在高 $\lvert\Im s\rvert$ 处相位 $\sim\lvert\Im s\rvert\lvert\log u\rvert$ 很大，400 点 Gauss–Legendre 不足以把围道积分压到机器精度；因此 C7 只到 $10^{-4}$–$10^{-3}$。我没有为这一步做更贵的独立高精度校验（时间预算）；**该步的严格性不依赖 C7**，但读者若要复核 (5.6)，应提高 $\tilde\Phi$ 的求积精度或改用分段。

**总结**：恒等式中**全部可机械验证的组合事实**（$\ell$ 范围、符号、双和=显式和、$D=0$ 的确切条件、$\int J=0$、$J(k)$ 的零点结构、$S_N$ 的 Euler 乘积与留数、Beta 恒等式）都通过了独立核对。定理 6.1 的**解析部分**（围道移动、Fubini、衰减）由 §2–§5 的证明保证。

---

## 10. 与项目其他部分的关系（口径与状态）

1. **与 h6 的关系**：h6 在**离散算子**意义上独立验证了 (6.1) 的两条决定性情形（全恒等式 $\ell=\pm1,\pm2$、$k=1,2$：$1.14\times10^{-7}$；纯新项：$1.18\times10^{-6}$）。本文件提供对应的**连续/解析证明**。两者互补：h6 是"公式对不对"的数值证据，本文件是"为什么对"的证明。
2. **与 h5 的关系**：h5 的推导骨架正确；本文件把每一步写成可独立检查的引理，并更正 §0.2 的三处（$L_+$ 饱和上界、$\int J=0$ 的完整证明、$S_N$ Euler 局部因子），同时把 h5 的"$\ell$ 上界 $\lceil b_g\rceil-1$ / $K_{\max}$"收紧为 $\lceil b_g-a_f\rceil-1$ / $\lceil b_f+b_g\rceil-1$。h5 的 Step 2（$Q/\delta_N=0.9916$ 等）**不在本文件范围**，且因 factor-2 bug 其 $\delta_N$ 与 $Q/\delta_N$ 应以 h7 的更正版为准（h6 §5 已判：h5 的 $0.9916$ 作废，改用 h7 的 $1.0039$）。
3. **与 h7 的关系**：h7 的 $\delta_N$ 更正与本文件的 $S(kN)$ 口径一致（同一个 $S_{\rm sing}$ 函数）。若 h7 报 $Q/\delta_N=1.0039$，则"$Q>\delta_N$"这一**数值**事件成立；但**定理 6.1 只给恒等式，不给 $Q$ 的下界**——把 (6.1) 变成 $\lVert T_N\rVert$ 的下界仍需 Cauchy–Schwarz（r/rw/a Theorem 5.1）与族优化（h5/h7 的 Step 2）。
4. **与 $\delta_N(30030)=0.4323102395875476$ 的关系**：见 §7.3–7.4；定理本身不含 $\delta_N$。
5. **状态标签**：恒等式 **【已证·条件性】（GRH(N) + L–L 1–7,9,11,13）**。这是 RIG 项目"第一块基石"，**不再是 gate**；后续 gate 转移为：(a) h5/h7 Step 2 的独立算子校验与网格收敛；(b) 把恒等式右端变成 $\lVert T_N\rVert$ 下界的定量估计（Buchstab/Maier 型输入，即 r/rw/a 第二部分）。

---

## 11. 诚实缺口清单（最终）

1. **【需要 Li–Liu §3–§7 的黑箱】**：§1.4 表的 10 条（L–L 1,2,3,4,5,6,7,9,11,13）。本文件没有重证它们；这是"条件性"的一部分。特别是 L–L 3（再生核与 (5.8) 的增长界）、L–L 7（$E_N$ 在 $\Omega$ 全纯）、L–L 11（泛函连续与范数）若被质疑，本文件不能替它们背书。
2. **【需要 $\mathrm{GRH}(N)$】**：不可去（§6.4）。**这是恒等式唯一的解析条件**；若某个零点偏离，P 项围道移动会拾取留数，右端多出零点项（§3.2 注）。
3. **【需要支撑分离 $b_f<a_g$】**：不可去（§6.4）。若要让支撑相交，需要额外工作：(i) P 项的对角类 $\ell=0$；(ii) $\Theta_D$ 的显式整数和；(iii) $J$ 支撑含 $0$ 时 $\tilde J$ 的正则化与 $w=1$ 分析。**RIG 不需要**（$f$ 窄左、$g$ 宽右）。
4. **【数值侧的缺口，不是本文件的】**：h5/h7 Step 2 的 $Q$ 值仍需独立算子管线校验（新项 $\ell\ge2$、$k\ge2$ 的权重）；本文件只保证"恒等式右端是正确的表达式"。C7（Mellin 归约的数值核对）只到 $10^{-4}$–$10^{-3}$，未做高精度复核（见 §9 说明）。
5. **【非缺口，但要说清】**：本文件不声称 $\lVert T_N\rVert$ 的任何下界，也不涉及 $\delta_N$、$Q$、$S_{\rm sing}$ 的数值实现（除 §7.3 的口径提醒）。定理 6.1 是**精确恒等式**，它的证明不需要任何数值输入。

---

## 附录 A：本文用到的初等恒等式

1. **Mellin 反演**（L–L (2.7)）：$\Phi(x)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi(s)x^{-s}ds$，$\tilde\Phi(s)=\int_0^\infty\Phi(u)u^{s-1}du$。
2. **分部积分**：$V=\Phi-u\Phi'\Rightarrow\tilde V(s)=(1+s)\tilde\Phi(s)$。
3. **三 Beta 积分**（L–L 9 的 (4.2)）：(5.8a–c)。
4. **奇特征正交性**（L–L (2.1)）：(3.7)。
5. **$K_-$ 的 Gamma 因子分解**（L–L 9 的 (4.4)）：$K_-(s,z)=2^{1-w}\Gamma(w)\cos(\pi w/2)X_1(s)X_1(z)$，$w=s+z$（仅在需要时用）。
6. **Euler 乘积比较**：引理 5.7 的逐素数比较。
7. **$S(N)P_N(1)=N/\varphi(N)$**：§5.5 末的连乘计算（RIG 的另一处口径检查点）。

## 附录 B：与 r/rw/a 的引理对应表

| r/rw/a | 本文件 | 变化 |
|---|---|---|
| Prop 3.3（双权矩阵元） | 命题 2.1 | 支撑假设**去掉**（证明未用到） |
| Lemma 4.1（$g_\chi$ 全纯） | 引理 3.1 | 不变（逐字） |
| Lemma 4.2（P 项） | 引理 3.2 | 第 (iv) 步重算：全部 $\ell$ 类、显式范围 (3.9)(3.10)、符号结构不变 |
| Lemma 4.3（D 项=0） | 引理 4.1 | 给出**确切条件** (4.2)（离散版），并说明与 $b_f+b_g$ 无关 |
| Lemma 4.4（$J$ 支撑/零点/零矩） | 引理 5.1 + 5.2 + 5.11 | $J(k\ge2)=0$ **不再成立**（只在 $b_f+b_g\le2$ 时成立）；$\int J=0$ **无条件**；$J(1)=0$ 只在 $g\equiv1$ 时成立 |
| Lemma 4.5（三 Beta 归约） | 引理 5.5 | 不变（把 Fubini 写细） |
| Lemma 4.6（$\Theta_K=0$） | 引理 5.7 + 5.9 + 5.11 | $\Theta_K$ **不恒为零**：$=\sum_{k=1}^{K_{\max}}S(kN)J(k)$；$w=1$ 仍可去（引理 5.2）|
| Theorem 4.7（枢纽恒等式） | 定理 6.1 | 一般 $(f,g)$ 的版本 |
| §1.3 的 L–L 8 | 引理 5.7 | **自证**（Euler 乘积 + 留数 $N/\varphi(N)$）|
