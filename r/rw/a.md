# r/rw/a/report.md — Hexagon §2 重写并严格化：算子、Riesz 向量与枢纽恒等式

**日期**：2026-11-24  **执行**：rw-a  **任务**：task-34
**范围**：falsify/hexagon.txt L56–L128（原文 §2 "Two opposite shifts"，含 L57–61 的 $B_N$ 定义、L66–69 的 Lemma 2.1、L71–127 的证明）。
**外部输入**：liu-goldbach.txt = J. Li, J. Liu, *A conditional proof of the Goldbach conjecture*（preprint）。本文所有 "L###" 行号均指 liu-goldbach.txt。
**配套数值复算**：r/rw/a/check.py（运行 ./.venv/bin/python r/rw/a/check.py；结果见 §9）。

---

## 0. 结论、分级与缺口（速览）

### 0.1 本文件重写了什么

原文 §2 有三个主张：

* **(2)**（范数公式）：对 $f\in C_c^\infty(0,\infty)$，
  $$\lVert v_f\rVert^2=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\,\frac{|f(u)/2-u f'(u)|^2}{1+(Nu)^{-2(\beta-\alpha)}}\,du .$$
* **(3)**（枢纽恒等式）：取 $f(u)=b(Nu)$，$g\in C_c^\infty(4/5,6/5)$ 且在 $[9/10,11/10]$ 上恒等于 1，则
  $$\langle T_N v_g,v_f\rangle=-\frac{B_N(b)}{N},\qquad
  B_N(b)=\sum_{1\le m<N\atop (m,N)=1}\Lambda(m)b(m)\big[\Lambda(N-m)-\Lambda(N+m)\big].$$
* **Lemma 2.1**：$\mathrm{GRH}(N)$ 下，若 $1\le H\le M<N/20$、$b$ 的支撑含于 $[M,2M]$ 且含于长度 $H$ 的区间、$\lVert b\rVert_\infty+H\lVert b'\rVert_\infty\le1$，则
  $$|B_N(b)|\ll M\sqrt{N/H}\,\lVert T_N\rVert .$$

本文件把三者写成**自足的定理—证明结构**，并把原文压缩到半页的 L100–124 展开为可逐步验证的论证。**关键修正**：原文 L73 的 $\Phi_f(u)=u f(u)$ 是笔误，正确为 $\Phi_f(u)=\sqrt u\,f(u)$（依据：Li–Liu (2.5) 为 $\Phi(u)=\sqrt u\,\varphi(u)$，见 L260–262；且只有 $\Phi=\sqrt u f$ 才给出 $V=\Phi-u\Phi'=\sqrt u(f/2-u f')$，即 (2) 的被积函数）。按字面读的后果见 §6。

### 0.2 判决（承接 r/hex/a/report.md 的 P2，并把它修好）

| 主张 | 修正后判决 | 依据 |
|---|---|---|
| (2) 范数公式 | **成立**【我们给出完整证明】 | Li–Liu Prop 7.4 (7.15)–(7.16) + Lemma 5.2；本文件 Theorem 2.4 |
| (3) 枢纽恒等式 | **成立**【完整证明；含双权矩阵元恒等式这一原文未写的新命题】 | 本文件 Prop. 3.3 + Lemma 4.2 + Lemma 4.3 + Lemma 4.6 |
| Lemma 2.1 | **成立**【由 (2)(3)+Cauchy–Schwarz 导出】 | 本文件 §5 |
| 原文 L73 $\Phi_f=uf$ | **笔误**，须改为 $\sqrt u f$ | §6 |

### 0.3 诚实分级（详见 §10）

* **A 级（原论文 Hexagon 已有）**：(2)(3) 与 Lemma 2.1 的**陈述**；L100–105 的路线骨架（"用再生核、1+s 抵消、移到实部 1、GRH 使无极点、Mellin 反演、正交性"）；$J(y)$ 的定义、$\int J=0$、$J(1)=0$、$J(k\ge2)=0$ 的断言。
* **B 级（Li–Liu 已有，作为黑箱输入）**：见 §1.3 的十三条。**它们没有在本文件中重证**，这是本文件唯一的系统性缺口（见 §10 D 级）。
* **C 级（本次补出的）**：
  1. **双权矩阵元恒等式**（Prop 3.3）：$\langle T_Nv_g,v_f\rangle$ 等于双权残差积分。Li–Liu 只证了对角情形 $f=g$（Thm 7.1）；原文 (3) 需要双权情形，其证明（共轭、围道反向、$E_N(s,\bar z)\to E_N(s,z)$）原文一字未写。
  2. **P 项的完整求值**（Lemma 4.2）：GRH(N) 的精确使用点、围道移动、水平积分消失、Mellin 反演、正交性、支撑选择、$g=1$ 的代入。
  3. **D 项 $=0$ 的完整证明**（Lemma 4.3）：支撑互斥。
  4. **K 项的完整证明**（Lemma 4.4–4.6）：$J(y)$ 的三 beta 归约（逐项证明）、$J$ 的支撑、$J(1)=0$、$\int J=0$、$J(k\ge2)=0$、$\tilde J$ 的整函数性与六阶衰减、$w=1$ 极点可去、termwise Mellin 反演。
  5. **范数公式 (2) 的完整证明**（Theorem 2.4）与 **Riesz 向量的显式表示**（Cor. 2.5）。
  6. **范数界的常数级证明**（Corollary 2.6）。
  7. **GRH(N) 使用清单**（§7）与**围道/留数清单**（§8）。
  8. **"口径"说明**（§1.2）：证明用模 $N$ 特征的 $g_\chi$ 口径，不需要 $g_{\rm prim}+e_\chi$ 分解；若换成本原口径，P 项求值会多出偶素数幂项。
  9. 数值复算（§9）：P 部分精确到 $5.2\times10^{-17}$；范数两种变量一致到 $10^{-16}$；Riesz 性质 $5\times10^{-14}$。

* **D 级（仍是缺口，逐条列出）**：
  1. **【需要 Li–Liu §3–§7 的十三条命题】**：特别是 Prop 4.5（$E_N$ 在 $\Omega$ 上全纯）、Lemma 3.4（GRH 下 $g_\chi$ 的一致竖直界）、Prop 5.3/5.4（算子实现与再生核）、Prop 7.4（泛函范数）。本文件把它们当输入；若要"从零自足"，需重写 Li–Liu 的这些节（这是 Li–Liu 论文的主体，远超本任务 60 分钟的范围）。
  2. **【需要 Bochner 积分极限过程的逐字引用】**：Prop 3.3 步骤 1 给出了该表示的独立短证明（用 (5.7) 的 $\lVert k_s\rVert$ 界 + Mellin 衰减）；仅在"$\psi$ 稠密性"一步引用 Li–Liu Prop 7.4 的证明。
  3. **【需要】** 若要把"P 项的围道移动"写成完全无估计的版本，可以不引用 Lemma 3.4 而用 Phragmén–Lindelöf 凸性定理重做水平积分消失；本文件没有写这条替代路线。
  4. **【需要】** 本文件不涉及 §3 的应用（$B_N(b)\gg H$、Buchstab、Maier/FKGMT），那是第二部分。
  5. **【说明，非缺口】** Li–Liu 是 preprint；整条链的"严格性"以 Li–Liu 的上述命题成立为前提。Hexagon 原稿的结论因此仍是**条件性**的（Dirichlet GRH + Li–Liu 框架）。

---

## 1. 记号与外部输入

### 1.1 条带、Hardy 空间、内积

固定**偶数** $N>e^{10}$，记
$$
\alpha=\alpha_N=\frac1{\log N},\qquad \beta=\frac18,\qquad \Delta=\beta-\alpha,\qquad \sigma_*=\frac19,
$$
$$
S_N=\{s:\ \alpha<\Re s<\beta\},\qquad H_N=H^2(S_N),\qquad
\Gamma_N=(\alpha+i\mathbb R)\sqcup(\beta+i\mathbb R),
$$
$H^2(S_N)$ 的定义是**配对竖直 $L^2$ 平均有界**（Li–Liu (5.1)，L1365–1379）。每条边界线按**正弧长**计，内积
$$
\langle h_1,h_2\rangle_{H_N}=\int_{\Gamma_N}h_1(s)\overline{h_2(s)}\,|ds|
\qquad(\text{对第一个变量线性}),
$$
即 Li–Liu (2.16)（L436–443）。记
$$
w_{H,N}(\tau)=e^{2\alpha\tau}+e^{2\beta\tau},\qquad
(U_H\psi)(s)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)e^{s\tau}\,d\tau .
$$
由 Li–Liu **Lemma 5.2**（L1399–1442）：$U_H$ 是 $L^2(\mathbb R,w_{H,N}(\tau)d\tau)\to H_N$ 的**等距同构**，且
$$
\lVert h\rVert_{H_N}^2=\int_{\mathbb R}|\psi(\tau)|^2w_{H,N}(\tau)\,d\tau
\quad\text{当 }h=U_H\psi .
\tag{1.1}
$$

### 1.2 三个核、算子、以及"口径"说明

按 Li–Liu (2.6)(2.11)(2.9)(2.13)（L267–273, L344–368, L339–341, L419–423）：
$$
P_N(s,z)=\frac{2}{\varphi(N)}\sum_{\chi\in X_N^-}g_\chi(s)g_{\bar\chi}(z),
\qquad g_\chi(s)=\frac{L'}{L}\Big(\frac12+s,\chi\Big),
$$
$$
D_N(w)=\sum_{n\ge1\atop(n,N)=1}\frac{\Lambda^2(n)}{n^{1+w}},
\qquad
K_N(s,z)=N^{-s-z}S_N(s+z)K_-(s,z),
$$
$$
S_N(w)=\sum_{k\ge1}\frac{S(kN)}{k^{w}}\quad(\Re w>1),\qquad
S(N)=2C_2\prod_{p\mid N\atop p>2}\frac{p-1}{p-2},
$$
$$
K_-(s,z)=B(1/2-s,s+z)+B(1/2-z,s+z)-B(1/2-s,1/2-z).
$$
残差核与算子（Li–Liu (2.17)，L444–448）：
$$
E_N(s,z)=P_N(s,z)-D_N(s+z)-K_N(s,z),
\tag{1.2}
$$
$$
(T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}\,h(z)\,|dz| .
\tag{1.3}
$$

$X_N^-$ 是模 $N$ 的**一切奇特征**（$\chi(-1)=-1$），**包括非本原特征**，在非单位处取 0（Li–Liu L231–232, L728–731）。这一点在本文件的 P 项求值中是**实质性的**：见 §4.1(iv)。

> **口径说明（与 技术报告 §2 对齐）**。证明中 $g_\chi$ 始终是**模 $N$ 特征**的对数导数。在 $\Re s=1$ 处它的 Dirichlet 级数是
> $$g_\chi(s)=-\sum_{n\ge1\atop(n,N)=1}\frac{\Lambda(n)\chi(n)}{n^{1/2+s}}$$
> ——只含**单位** $n$。若数值实现中改用本原特征，则 $g_\chi=g_\chi^{\rm prim}+e_\chi(\tfrac12+s)$（技术报告 §2 的 $e_\chi(u)=\chi(2)\log2/(2^u-\chi(2))$），必须把 $e_\chi$ 加回；否则 P 项会出现偶素数幂（例如 $n=2^k$）的额外项，正交性不再给出干净的 $B_N(b)$。本文件的**解析证明本身不分解**，故对 $e_\chi$ 问题免疫。

### 1.3 本文件使用的 Li–Liu 命题清单（黑箱输入）

| 编号 | 内容 | liu-goldbach.txt 行号 |
|---|---|---|
| L-L 1 | **Lemma 5.2**：Fourier–Laplace 表示是到 $H_N$ 的等距同构，(5.3) 边界范数 | L1399–1442 |
| L-L 2 | **Prop 5.3**：$T_N$ 是 $H_N$ 上紧的自伴 Hilbert–Schmidt 算子，$\lVert T_N\rVert=\sup_j|\mu_j|$ | L1458–1522 |
| L-L 3 | **Prop 5.4**：再生核 $k_z(s)=\frac1{4\Delta}\csc\frac{\pi(s+\bar z-2\alpha)}{2\Delta}$，$h(z)=\langle h,k_z\rangle$；$\lVert k_s\rVert^2\le 1/(8d_N(s))$；$|E_N(s,\bar z)|\le \lVert T_N\rVert|1+s||1+z|/\sqrt{8d_N(s)d_N(z)}$ | L1530–1569（(5.6)–(5.9)） |
| L-L 4 | **Prop 3.2**：GRH(N) 下 $P_N(s,z)$ 在 $\Re s,\Re z>0$ 上联合全纯，且 $P_N(s,z)=P_N(z,s)$、$P_N(s,z)=P_N(\bar s,\bar z)$ | L815–847 |
| L-L 5 | **Lemma 3.4**：GRH(N) 下对紧区间 $I\subset(0,\infty)$，$|g_\chi(\sigma+it)|\ll_I\log^2N(|t|+2)$（$\sigma\in I$） | L884–924（(3.9)） |
| L-L 6 | **Prop 4.4**：$K_N$ 无条件全纯延拓到 $\Omega=\{0<\Re s,\Re z<3/2\}$ | L1184–1196 |
| L-L 7 | **Prop 4.5**：GRH(N) 下 $E_N$ 在 $\Omega$ 上全纯，$E_N(s,z)=E_N(z,s)$，$E_N(s,z)=E_N(\bar s,\bar z)$ | L1213–1222 |
| L-L 8 | **Lemma 4.3**：$S_N$ 亚纯延拓到 $\Re w>0$，唯一单极点在 $w=1$，留数 $N/\varphi(N)$；$|S_N(w)|\ll_{\sigma_-\sigma_+}\frac{N}{\varphi(N)}(1+|\Im w|)$ | L1118–1171（(4.5)–(4.6)） |
| L-L 9 | **Lemma 4.1**：三个 Beta 积分恒等式 (4.2)（无条件） | L1027–1061 |
| L-L 10 | **Lemma 7.1**：(7.1) 的 Mellin 衰减 $\tilde\Phi(\sigma+it)\ll(1+|t|)^{-6}$；GRH(N) 下 (7.2)(7.3) 的 $P_\chi,P(N)$ 围道表示 | L2301–2336 |
| L-L 11 | **Prop 7.4**：泛函 $\ell_N$ 连续、与内围道无关，且 (7.15)(7.16) 给出精确范数 | L2540–2585 |
| L-L 12 | **Lemma 7.2**：模型积分与对角积分的求值；含 $H_0$ 的 Mellin 归约、$w$-围道移动、termwise 反演 (7.8)–(7.12) | L2367–2464 |
| L-L 13 | **Thm 7.1**：对角情形 $r(N)=\langle T_Nv_N,v_N\rangle$；Bochner 表示 $v_N=\frac1{2\pi}\int\Psi_N(\sigma_*+iy)k_{\sigma_*+iy}dy$ | L2599–2632 |

此外只用到初等事实：$\alpha_N<1/9$、$\beta=1/8$、$\Delta>0$、$N^{2\alpha_N}=e^2$（$N>e^{10}$ 时 $\alpha_N<0.1$），及 Euler Beta 函数定义。

---

## 2. 测试函数、Riesz 向量、范数公式 (2)

### 2.1 测试函数类

**约定 2.1（$f$ 与 $b$；$g$）**
* $b:\mathbb R\to\mathbb R$ 光滑，$\mathrm{supp}\,b\subset(0,N/10)$。定义
  $$f(u)=b(Nu)\qquad(u>0).$$
  于是 $f\in C_c^\infty(0,\infty)$，$\mathrm{supp}\,f\subset(0,1/10)$。
  在 Lemma 2.1 的情形还要求 $\mathrm{supp}\,b\subset[M,2M]\cap J$，其中 $1\le H\le M<N/20$、$J$ 是长度 $H$ 的区间。
* $g:\mathbb R\to\mathbb R$ 光滑，$g\in C_c^\infty(4/5,6/5)$，且在 $[9/10,11/10]$ 上 $g\equiv1$。于是 $\mathrm{supp}\,g\subset(4/5,6/5)$。

注意两条支撑的**强分离**：
$$
\mathrm{supp}\,f\subset(0,1/10),\qquad \mathrm{supp}\,g\subset(4/5,6/5).
\tag{2.1}
$$

### 2.2 伴随权、泛函、Riesz 向量

对**实值** $w\in C_c^\infty(0,\infty)$（下文 $w$ 代表 $f$ 或 $g$）定义
$$
\Phi_w(u)=\sqrt u\,w(u),\qquad
\tilde\Phi_w(s)=\int_0^\infty\Phi_w(u)u^{s-1}du ,
\tag{2.2}
$$
$$
V_w(u)=\Phi_w(u)-u\Phi_w'(u)=\sqrt u\,\Big(\frac{w(u)}2-u w'(u)\Big),
\qquad
\tilde V_w(s)=(1+s)\tilde\Phi_w(s).
\tag{2.3}
$$
（第二式：分部积分 $\int u\Phi'u^{s-1}du=-s\tilde\Phi$，边界项由 $\Phi$ 的紧支撑消失。）
对 $\alpha<\sigma<\beta$，定义泛函
$$
\ell_w(h)=\frac1{2\pi i}\int_{(\sigma)}N^s\tilde\Phi_w(s)(1+s)h(s)\,ds
=\frac1{2\pi i}\int_{(\sigma)}N^s\tilde V_w(s)h(s)\,ds,\qquad h\in H_N .
\tag{2.4}
$$
由 L-L 11（Prop 7.4），$\ell_w$ 是 $H_N$ 上连续泛函且**与 $\sigma\in(\alpha,\beta)$ 的选取无关**。记 $v_w\in H_N$ 为 $\ell_w$ 的 Riesz 向量：
$$
\ell_w(h)=\langle h,v_w\rangle\qquad\forall h\in H_N .
\tag{2.5}
$$
再记 $\Psi_w(s)=N^s\tilde\Phi_w(s)(1+s)=N^s\tilde V_w(s)$。

### 2.3 显式表示与范数公式 (2)

**Theorem 2.4（Riesz 向量与范数公式）** 设 $w\in C_c^\infty(0,\infty)$ 实值，$\alpha<\sigma<\beta$。则
$$
\boxed{\ \psi_{v_w}(\tau):=\frac{V_w(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad
v_w=U_H\psi_{v_w}\ }
\tag{2.6}
$$
（$v_w$ 的 "加权 Fourier–Laplace 密度" 就是 $\psi_{v_w}$，见 (1.1)），并且
$$
\boxed{\ \lVert v_w\rVert_{H_N}^2=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\,
\frac{|w(u)/2-u w'(u)|^2}{1+(Nu)^{-2\Delta}}\,du\ }
\tag{2.7}
$$
即原文的 **(2)**。

**证明**。
**步骤 1（泛函的 Mellin 形式）**。先对紧支撑密度 $\psi\in C_c^\infty(\mathbb R)$ 计算。由 (2.4)、(2.3) 与 $U_H$ 的定义，
$$
\ell_w(U_H\psi)
=\frac1{2\pi i}\int_{(\sigma)}N^s\tilde V_w(s)\cdot\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)e^{s\tau}d\tau\,ds .
$$
交换积分：$\tilde V_w$ 在竖线上可积（L-L 10 的 (7.1)，或直接用 $V_w\in C_c^\infty$ 做六次分部积分），$\psi$ 紧支撑。于是
$$
\ell_w(U_H\psi)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)\left(\frac1{2\pi i}\int_{(\sigma)}\tilde V_w(s)\,(Ne^{\tau})^sds\right)d\tau
=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)V_w\big((Ne^{\tau})^{-1}\big)d\tau .
$$
最后一步是 Mellin 反演 $V_w(u)=\frac1{2\pi i}\int_{(\sigma)}\tilde V_w(s)u^{-s}ds$（取 $u^{-s}=(Ne^\tau)^s$，即 $u=e^{-\tau}/N$）。因此
$$
\ell_w(U_H\psi)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)V_w(e^{-\tau}/N)\,d\tau .
\tag{2.8}
$$
**步骤 2（稠密性）**。由 L-L 11（Prop 7.4 的证明：$e^{2\sigma\tau}\le w_{H,N}(\tau)$ 给出内围道限制的 $L^2$ 有界性、$(1+s)\tilde\Phi_w(s)$ 平方可积），(2.8) 对一切 $\psi\in L^2(\mathbb R,w_{H,N}d\tau)$ 成立（$C_c^\infty$ 稠密 + 两边连续）。由 $U_H$ 等距（L-L 1），
$$
\ell_w(h)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\psi_h(\tau)V_w(e^{-\tau}/N)\,d\tau,\qquad h=U_H\psi_h .
\tag{2.9}
$$
**步骤 3（加权 $L^2$ 的 Riesz 向量）**。在加权空间 $L^2(w_{H,N}d\tau)$ 中，(2.9) 的 Riesz 向量是密度
$$
\psi_{v_w}(\tau)=\frac{V_w(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)}
$$
（$w_{H,N}>0$，$V_w(e^{-\tau}/N)$ 紧支撑于 $\tau$，故 $\psi_{v_w}\in L^2(w_{H,N}d\tau)$）。即对一切 $\psi$，
$$
\frac1{\sqrt{2\pi}}\int\psi(\tau)V_w(e^{-\tau}/N)d\tau=\int\psi(\tau)\overline{\psi_{v_w}(\tau)}\,w_{H,N}(\tau)d\tau,
$$
因为 $V_w$ 实值（$w$ 实值）。由 $U_H$ 等距，$v_w=U_H\psi_{v_w}$，这就是 (2.6)。
**步骤 4（范数）**。由 (1.1) 与 (2.6)，
$$
\lVert v_w\rVert^2=\int_{\mathbb R}|\psi_{v_w}(\tau)|^2w_{H,N}(\tau)d\tau
=\frac1{2\pi}\int_{\mathbb R}\frac{|V_w(e^{-\tau}/N)|^2}{w_{H,N}(\tau)}\,d\tau .
$$
换变量 $\tau=-\log(Nu)$（$d\tau=-du/u$，$u=e^{-\tau}/N$）：
$$
w_{H,N}(\tau)=(Nu)^{-2\alpha}+(Nu)^{-2\beta}=(Nu)^{-2\alpha}\big(1+(Nu)^{-2\Delta}\big),
$$
故
$$
\lVert v_w\rVert^2=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|V_w(u)|^2}{1+(Nu)^{-2\Delta}}\,\frac{du}{u}
=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|w/2-uw'|^2}{1+(Nu)^{-2\Delta}}\,du,
$$
其中最后一步用 $|V_w|^2=u|w/2-uw'|^2$。这就是 (2.7)。$\square$

**注 2.5（显式表示）**。(2.6) 与 certify/report.md §1.1 的公式 $\psi_{v_f}(\tau)=V_f(e^{-\tau}/N)/(\sqrt{2\pi}w_H(\tau))$ 一致；它的显式推论是
$$
v_w(s)=\frac1{2\pi}\int_{\mathbb R}\frac{V_w(e^{-\tau}/N)}{w_{H,N}(\tau)}\,e^{s\tau}d\tau .
$$

### 2.4 两个范数界（原文 L125–127 的严格化）

**Corollary 2.6** (i) 对 §2.1 的 $g$：$\lVert v_g\rVert_{H_N}\ll 1$，常数只依赖 $g$（不依赖 $N$）。
(ii) 对 $f(u)=b(Nu)$，若 $1\le H\le M<N/20$、$\mathrm{supp}\,b\subset[M,2M]$ 且含于长度 $H$ 的区间、$\lVert b\rVert_\infty+H\lVert b'\rVert_\infty\le1$，则
$$
\lVert v_f\rVert_{H_N}\le \frac{5e}{2\sqrt{2\pi}}\,\frac{M}{\sqrt{NH}} .
\tag{2.10}
$$

**证明** (i) $u\in(4/5,6/5)$ 时 $Nu\in(N/2,2N)$，故
$$
(Nu)^{2\alpha_N}=\exp\Big(\frac{2\log(Nu)}{\log N}\Big)\le e^{2+o(1)}=O(1),
$$
而 $1+(Nu)^{-2\Delta}\ge1$。因此由 (2.7)，
$$
\lVert v_g\rVert^2\le\frac{C}{2\pi}\int_{4/5}^{6/5}\Big|\frac g2-ug'\Big|^2du\ll_g1 .
$$
(ii) 令 $v=Nu$（$v\in[M,2M]$，$du=dv/N$，$u f'(u)=v b'(v)$）。由 (2.7)，
$$
\lVert v_f\rVert^2=\frac1{2\pi N}\int_M^{2M}v^{2\alpha}\frac{|b(v)/2-vb'(v)|^2}{1+v^{-2\Delta}}\,dv .
$$
在 $v\in[M,2M]$ 上，$v\le 2M<N/10<N$，故 $v^{2\alpha_N}=e^{2\log v/\log N}\le e^2$；又 $1+v^{-2\Delta}\ge1$，且
$$
\Big|\frac{b(v)}2-vb'(v)\Big|\le\frac{\lVert b\rVert_\infty}2+2M\lVert b'\rVert_\infty
\le\frac12+\frac{2M}{H}\le\frac{5M}{2H}
$$
（用了 $H\le M$）。最后 $\mathrm{supp}\,b$ 含于长度 $H$ 的区间，故其测度 $\le H$。于是
$$
\lVert v_f\rVert^2\le\frac{e^2}{2\pi N}\Big(\frac{5M}{2H}\Big)^2H=\frac{25e^2}{8\pi}\cdot\frac{M^2}{NH},
$$
即 (2.10)。$\square$

---

## 3. 枢纽恒等式 (3) 的前半：矩阵元 = 双权残差积分

本节把"把两个泛函作用到再生核上"（原文 L100–101 的一句话）写成命题。**这是原文没有证明、Li–Liu 只证了对角情形（Thm 7.1）的那一步。**

### 3.1 两个初等引理

**Lemma 3.1（共轭不变量）** 设 $w\in C_c^\infty(0,\infty)$ 实值。则
$$
\tilde\Phi_w(\bar s)=\overline{\tilde\Phi_w(s)},\qquad
\tilde V_w(\bar s)=\overline{\tilde V_w(s)},\qquad
\Psi_w(\bar s)=\overline{\Psi_w(s)} .
$$
特别地，$V_w$ 在 $(0,\infty)$ 上实值。

**证明**：$\tilde\Phi_w(\bar s)=\int\Phi_w(u)u^{\bar s-1}du=\overline{\int\Phi_w(u)u^{s-1}du}$（$\Phi_w$ 实值）；(2.3) 给出 $\tilde V_w$ 的同一性质；$\Psi_w(s)=N^s\tilde V_w(s)$，$N$ 为实数，故成立。$\square$

**Lemma 3.2（围道反向 = 共轭）** 设 $F$ 在竖线 $(\sigma)$ 的邻域连续、相应反常积分收敛。则
$$
\int_{(\sigma)}F(\bar w)\,dw=\int_{(\sigma)}F(z)\,dz .
$$
**证明**：参数化 $w=\sigma+it$（$t:-\infty\to\infty$），$dw=i\,dt$，$\bar w=\sigma-it$。令 $t=-u$：
$$
\int_{(\sigma)}F(\bar w)dw=i\int_{-\infty}^{\infty}F(\sigma-it)dt
=i\int_{\infty}^{-\infty}F(\sigma+iu)(-du)=i\int_{-\infty}^{\infty}F(\sigma+iu)du=\int_{(\sigma)}F(z)dz . \ \square
$$

### 3.2 矩阵元恒等式

**Proposition 3.3（双权矩阵元）** 设 $f,g\in C_c^\infty(0,\infty)$ **实值**，$\mathrm{supp}\,f\subset(0,1/10)$，$\mathrm{supp}\,g\subset(4/5,6/5)$。对任意 $\alpha<\sigma<\beta$，
$$
\boxed{\ \langle T_Nv_g,v_f\rangle
=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)\,E_N(s,z)\,ds\,dz\ }
\tag{3.1}
$$
（两条围道均竖直向上）。右端绝对收敛。

**证明**。
**步骤 1（Riesz 向量的 Bochner 表示）**。由 (2.5) 与再生性 $h(s)=\langle h,k_s\rangle$（L-L 3），对 $h\in H_N$，
$$
\ell_w(h)=\frac1{2\pi i}\int_{(\sigma_w)}\Psi_w(s)h(s)ds
=\frac1{2\pi i}\int_{(\sigma_w)}\Psi_w(s)\langle h,k_s\rangle ds
=\Big\langle h,\ \frac1{2\pi i}\int_{(\sigma_w)}\overline{\Psi_w(s)}\,k_s\,ds\Big\rangle .
$$
这里交换合法：$|\langle h,k_s\rangle|\le\lVert h\rVert\lVert k_s\rVert$，由 L-L 3 的 (5.7)
$$
\lVert k_s\rVert^2\le\frac1{8d_N(s)},\qquad d_N(s)=\min(\Re s-\alpha,\beta-\Re s),
$$
在 $(\sigma_w)$ 上 $d_N\ge c>0$；又 $|\Psi_w(s)|\ll_w(1+|\Im s|)^{-6}$（L-L 10 的 (7.1)），故被积函数可积。因此
$$
v_w=\frac1{2\pi i}\int_{(\sigma_w)}\overline{\Psi_w(s)}\,k_s\,ds .
\tag{3.2}
$$
（Bochner 积分；即 L-L 13 中表示的共轭写法。）

**步骤 2（展开矩阵元）**。由内积对第一变量线性、对第二变量共轭线性：
$$
\langle T_Nv_g,v_f\rangle
=\frac1{2\pi i}\int_{(\sigma_g)}\overline{\Psi_g(w)}\,\langle T_Nk_w,v_f\rangle\,dw,
$$
$$
\langle T_Nk_w,v_f\rangle
=\frac1{2\pi i}\int_{(\sigma_f)}\Psi_f(s)\,\langle T_Nk_w,k_s\rangle\,ds .
$$
由再生核的核表示（L-L 3 的证明，L1564–1568）
$$
\langle T_Nk_w,k_s\rangle=\frac{E_N(s,\bar w)}{(1+s)(1+\bar w)} .
\tag{3.3}
$$
所以
$$
\langle T_Nv_g,v_f\rangle
=\frac1{(2\pi i)^2}\int_{(\sigma_g)}\int_{(\sigma_f)}
\overline{\Psi_g(w)}\,\Psi_f(s)\,
\frac{E_N(s,\bar w)}{(1+s)(1+\bar w)}\,ds\,dw .
\tag{3.4}
$$
**步骤 3（绝对收敛与 Fubini）**。在 $s\in(\sigma_f)$、$w\in(\sigma_g)$ 上，$d_N(s),d_N(w)\ge c>0$，L-L 3 的 (5.8) 给出
$$
|E_N(s,\bar w)|\le \lVert T_N\rVert\,\frac{|1+s|\,|1+w|}{\sqrt{8d_N(s)d_N(w)}}\le C_N(1+|s|)(1+|w|).
$$
又 $|\Psi_f(s)|\le C_f(1+|\Im s|)^{-5}$（含因子 $1+s$），$|\Psi_g(w)|$ 同理。因此 (3.4) 的被积函数被 $C(1+|\Im s|)^{-4}(1+|\Im w|)^{-4}$ 控制，在 $\mathbb R^2$ 上可积；Fubini 与两次交换均合法。

**步骤 4（把第二个变量从 $\bar w$ 换成 $z$）**。对 (3.4) 的内层 $w$-积分用 Lemma 3.2：取（固定 $s$）
$$
F(w)=\overline{\Psi_g(w)}\,\frac{E_N(s,\bar w)}{1+\bar w}.
$$
由 Lemma 3.1，
$$
F(\bar z)=\overline{\Psi_g(\bar z)}\,\frac{E_N(s,z)}{1+z}=\Psi_g(z)\,\frac{E_N(s,z)}{1+z}.
$$
于是
$$
\int_{(\sigma_g)}\overline{\Psi_g(w)}\frac{E_N(s,\bar w)}{1+\bar w}dw
=\int_{(\sigma_g)}\Psi_g(z)\frac{E_N(s,z)}{1+z}dz .
$$
代回 (3.4)：
$$
\langle T_Nv_g,v_f\rangle
=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}
\Psi_f(s)\Psi_g(z)\frac{E_N(s,z)}{(1+s)(1+z)}\,ds\,dz,
$$
其中取 $\sigma_f=\sigma_g=\sigma$（两围道可独立移动）。最后用 $\Psi_f(s)=(1+s)N^s\tilde\Phi_f(s)$、$\Psi_g(z)=(1+z)N^z\tilde\Phi_g(z)$ 消去分母，得 (3.1)。$\square$

**注 3.4**（为什么 (3.1) 的右端是 $E_N(s,z)$ 而不是算子核里的 $E_N(s,\bar z)$）。这不是笔误：算子核 (1.3) 里出现 $E_N(s,\bar z)$，是因为 $T_N$ 作用在 $H_N$ 上、第二变量需共轭才成 Hermitian 核；而矩阵元经过"第二个泛函"后，共轭被 $\overline{\Psi_g(\bar z)}=\Psi_g(z)$ 与 Lemma 3.2 的围道反向一并吸收，最终落在 $E_N(s,z)$ 上。这与 Li–Liu (7.13) 中对角情形 $r_\sigma(N)$ 用 $E_N(s,z)$ 的围道积分完全一致（L2465–2471）。

---

## 4. 三项求值：证明 (3)

由 (3.1) 与 $E_N=P_N-D_N-K_N$（(1.2)），记
$$
\Theta_P=\frac1{(2\pi i)^2}\int\!\!\int N^{s+z}\tilde\Phi_f\tilde\Phi_gP_N,\quad
\Theta_D=\frac1{(2\pi i)^2}\int\!\!\int N^{s+z}\tilde\Phi_f\tilde\Phi_gD_N,\quad
\Theta_K=\frac1{(2\pi i)^2}\int\!\!\int N^{s+z}\tilde\Phi_f\tilde\Phi_gK_N,
$$
则
$$
\langle T_Nv_g,v_f\rangle=\Theta_P-\Theta_D-\Theta_K .
\tag{4.1}
$$
本节证明：**在 GRH(N) 下** $\Theta_P=-B_N(b)/N$，$\Theta_D=0$，$\Theta_K=0$。以下始终取 $0<\sigma\le1/9$，两围道为 $(\sigma)$。

### 4.1 P 项：$\Theta_P=-B_N(b)/N$（这里用了 GRH(N)）

**Lemma 4.1（$g_\chi$ 在 $\Re s>0$ 无极点）** 设 $\mathrm{GRH}(N)$ 成立。则对每个 $\chi\in X_N^-$，$g_\chi(s)=\frac{L'}L(\frac12+s,\chi)$ 在 $\Re s>0$ 上全纯。

**证明**（Li–Liu Prop 3.2 的证明，L833–839 的展开）。设 $\chi_*$ 是诱导 $\chi$ 的本原特征，导子 $d_\chi\mid N$。则
$$
L(u,\chi)=L(u,\chi_*)\prod_{p\mid N,\ p\nmid d_\chi}\big(1-\chi_*(p)p^{-u}\big).
$$
（$u=\frac12+s$。）$L'/L(u,\chi)$ 的极点来自：
1. $L(u,\chi_*)$ 的零点。$\chi$ 为奇特征，故 $\chi_*\ne\chi_0$，$L(u,\chi_*)$ 为整函数；非平凡零点 $\rho$ 满足 $\Re\rho=\frac12$（GRH(N)），对应 $s=\rho-\frac12$，$\Re s=0$；平凡零点 $\Re u\le0$，对应 $\Re s\le-\frac12$。
2. Euler 因子的零点：$p^u=\chi_*(p)$。因 $|p^u|=p^{\Re u}$ 而 $|\chi_*(p)|\in\{0,1\}$，故要么 $\chi_*(p)=0$（此时因子为 1，不产生零点），要么 $\chi_*(p)=1$ 且 $\Re u=0$，即 $u=\frac{2\pi ik}{\log p}$，对应 $\Re s=-\frac12$。
综上，$g_\chi$ 的极点全部满足 $\Re s\le0$（其中 $s=0$ 上可能有极点，当 $L(\frac12,\chi_*)=0$ 时；但 $s=0$ 在 $(\sigma)$ 的左侧）。故 $g_\chi$ 在 $\Re s>0$ 全纯。$\square$

**Lemma 4.2（P 项求值）** 设 GRH(N)。$f,g$ 如 §2.1，$0<\sigma\le1/9$。则
$$
\Theta_P=\frac2{\varphi(N)}\sum_{\chi\in X_N^-}P_\chi^f\,\overline{P_\chi^g}
=-\frac{B_N(b)}{N},
\tag{4.2}
$$
其中
$$
P_\chi^f=\frac1{\sqrt N}\sum_{m\ge1\atop(m,N)=1}\Lambda(m)\chi(m)f(m/N),
\qquad
P_\chi^g=\frac1{\sqrt N}\sum_{n\ge1\atop(n,N)=1}\Lambda(n)\chi(n)g(n/N).
\tag{4.3}
$$

**证明**。
**(i) 两个围道移到 $\Re s=\Re z=1$，不跨过任何极点。** 由 Lemma 4.1，每个 $g_\chi$ 在 $0<\Re s<1$ 内没有极点（极点都在 $\Re s\le0$），故从 $(\sigma)$ 到 $(1)$ 的移动不跨过极点。水平方向的消失：在矩形边 $s=x\pm iT$（$\sigma\le x\le1$）上，
$$
|N^s\tilde\Phi_f(s)g_\chi(s)|\le N\cdot C_f(1+T)^{-6}\cdot C\log^2N(T+2)\longrightarrow0\quad(T\to\infty),
$$
用了 L-L 10 的 (7.1) 与 L-L 5 的 (3.9)（**GRH(N) 的第二处使用：一致竖直界**）。另一变量 $z$ 的围道先固定不动，其被积函数在 $z\in(\sigma)$ 上可积（同样由 (3.9)+(7.1)）。先移 $s$ 再移 $z$，两次都无极点跨过、水平项消失。故
$$
\Theta_P=\frac2{\varphi(N)}\sum_{\chi\in X_N^-}\frac1{(2\pi i)^2}\int_{(1)}\int_{(1)}N^{s+z}\tilde\Phi_f(s)\tilde\Phi_g(z)g_\chi(s)g_{\bar\chi}(z)\,ds\,dz .
\tag{4.4}
$$
**注**：**没有任何非零留数**。若 GRH(N) 不成立、某个 $\rho$ 满足 $\Re\rho>\frac12$，则 $g_\chi$ 在 $s_0=\rho-\frac12$（$0<\Re s_0<\frac12$）有极点，移动围道会拾取留数
$$
N^{s_0}\tilde\Phi_f(s_0)\cdot\frac1{2\pi i}\int_{(\sigma)}N^z\tilde\Phi_g(z)g_{\bar\chi}(z)dz ,
$$
(3) 的右端就会出现对例外零点的求和；这就是 GRH(N) 在 (3) 中的**唯一**解析作用。

**(ii) 在 $\Re s=\Re z=1$ 展开对数导数。** 因 $\chi$ 是模 $N$ 特征（非单位处取 0），
$$
g_\chi(s)=\frac{L'}L\Big(\frac12+s,\chi\Big)=-\sum_{m\ge1\atop(m,N)=1}\frac{\Lambda(m)\chi(m)}{m^{1/2+s}}\qquad(\Re s>1/2),
\tag{4.5}
$$
在 $\Re s=1$ 绝对收敛；由 (7.1) 的 Mellin 衰减，可逐项做 Mellin 反演。对 $n>0$，
$$
\frac1{2\pi i}\int_{(1)}N^s\tilde\Phi_f(s)n^{-s}ds
=n^{-1/2}\cdot\frac1{2\pi i}\int_{(1)}\tilde\Phi_f(s)\Big(\frac Nn\Big)^sds
=n^{-1/2}\Phi_f(n/N),
\tag{4.6}
$$
最后一步是 Mellin 反演（Li–Liu (2.7)：$\Phi_f(x)=\frac1{2\pi i}\int\tilde\Phi_f(s)x^{-s}ds$，取 $x=n/N$）。于是
$$
\frac1{2\pi i}\int_{(1)}N^s\tilde\Phi_f(s)g_\chi(s)ds
=-\sum_{m\ge1\atop(m,N)=1}\Lambda(m)\chi(m)\frac1{\sqrt N}f(m/N)
=-P_\chi^f,
$$
同理 $z$-积分为 $-\overline{P_\chi^g}$。代回 (4.4)（两个负号相消）得 (4.2) 的第一等式。

**(iii) 正交性。** 由 Li–Liu (2.1)（L234–237）：对 $(mn,N)=1$，
$$
\frac2{\varphi(N)}\sum_{\chi\in X_N^-}\chi(m)\chi(n)
=\mathbf 1_{m\equiv n\,(N)}-\mathbf 1_{m\equiv-n\,(N)} .
\tag{4.7}
$$
（"$(mn,N)=1$"的因子已由"$\chi$ 在非单位处为 0"吸收。）对 $\chi(m)\overline{\chi(n)}$ 的情形：因 $X_N^-$ 对复共轭封闭且 (4.7) 的右端为实，把 $\chi$ 换成 $\bar\chi$ 得同一右端。

**(iv) 支撑选择。** 展开 (4.2)：
$$
\Theta_P=\frac1N\sum_{m,n\ge1\atop(mn,N)=1}\Lambda(m)\Lambda(n)f(m/N)g(n/N)
\big(\mathbf 1_{m\equiv n}-\mathbf 1_{m\equiv-n}\big).
\tag{4.8}
$$
由 (2.1)，$f(m/N)\ne0\Rightarrow m<N/10$；$g(n/N)\ne0\Rightarrow 4N/5<n<6N/5$。
* 若 $m\equiv n\pmod N$：$0<n-m<6N/5$，故 $n=m+N$（$n=m$ 不可能，因 $n>4N/5>m$）。
* 若 $m\equiv-n\pmod N$：$4N/5<n+m<13N/10$，故 $n+m=N$。
（$n+m=kN$ 的其它 $k$ 不在范围。）又 $(mn,N)=1$ 等价于 $(m,N)=1$（当 $n=N\pm m$ 时 $(n,N)=(m,N)$）。于是
$$
\Theta_P=\frac1N\sum_{m<N/10\atop(m,N)=1}\Lambda(m)f(m/N)\Big[\Lambda(N+m)g\Big(1+\frac mN\Big)-\Lambda(N-m)g\Big(1-\frac mN\Big)\Big].
$$
当 $m<N/10$ 时 $1\pm m/N\in[9/10,11/10]$，故 $g(1\pm m/N)=1$。用 $f(m/N)=b(m)$ 得
$$
\Theta_P=\frac1N\sum_{m<N/10\atop(m,N)=1}\Lambda(m)b(m)\big[\Lambda(N+m)-\Lambda(N-m)\big]
=-\frac{B_N(b)}N .
$$
$\square$

### 4.2 D 项：$\Theta_D=0$（支撑互斥；不用 GRH）

**Lemma 4.3** $\Theta_D=0$。

**证明**。由 L-L 8（Lemma 4.3 前半，L1118–1120），$D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w}$ 在 $\Re w>0$ 绝对收敛；在 $(\sigma)\times(\sigma)$ 上 $\Re(s+z)=2\sigma>0$。由 (4.6) 型的 Mellin 反演（每个变量一次），
$$
\Theta_D=\sum_{n\ge1\atop(n,N)=1}\Lambda^2(n)n^{-1}\Phi_f(n/N)\Phi_g(n/N)
=\frac1N\sum_{n\ge1\atop(n,N)=1}\Lambda^2(n)f(n/N)g(n/N)=0,
$$
最后一步用 (2.1)：$f(n/N)g(n/N)\equiv0$。交换合法：$\sum\Lambda^2(n)n^{-1-2\sigma}<\infty$，且 Mellin 变换在 $(\sigma)$ 上可积（(7.1)）。$\square$

**注**：Hexagon L104–105 的 "the supports ... exclude the diagonal" 就是这一段的结论；对单个权 $f=g$ 则 $D$ 项非零（等于 Li–Liu 的 $D(N)$），所以双权是本质的。

### 4.3 K 项：$\Theta_K=0$（连续项；$J(y)$ 归约）

#### 4.3.1 $J(y)$ 的定义与三个基本事实

对 $y>0$ 定义
$$
J(y)=\int_0^\infty\Big[f(u)g(u+y)+g(u)f(u+y)-f(u)g(y-u)\Big]du .
\tag{4.9}
$$
（三项分别是 $C_{fg}(y)$、$C_{gf}(y)$、$J_0(y)$。）

**Lemma 4.4（$J$ 的支撑与零点）** 在 (2.1) 下：
1. $J\in C_c^\infty((0,\infty))$，$\mathrm{supp}\,J\subset(0.7,1.3)$；特别地 $J(k)=0$ 对一切整数 $k\ge2$；
2. $J(1)=0$；
3. $\int_0^\infty J(y)\,dy=0$。

**证明**。1. $C_{fg}(y)\ne0$ 要求存在 $u\in(0,1/10)$ 使 $u+y\in(4/5,6/5)$，即 $y\in(0.8-0.1,\,1.2-0)=(0.7,1.2)$。$C_{gf}(y)\ne0$ 要求 $u\in(4/5,6/5)$ 且 $u+y\in(0,1/10)$，给出 $y<1/10-4/5<0$，故 $y>0$ 时 $C_{gf}\equiv0$。$J_0(y)\ne0$ 要求 $u\in(0,1/10)$、$y-u\in(4/5,6/5)$，即 $y\in(0.8,1.3)$。故 $\mathrm{supp}\,J\subset(0.7,1.3)$。因 $f,g$ 光滑紧支撑，$J$ 光滑。$k\ge2$ 均 $>1.3$，故 $J(k)=0$。
2. 因 $u\in(0,1/10)$ 时 $u+1\in(1,1.1)\subset[0.9,1.1]$，故 $g(u+1)=1$；又 $1-u\in(0.9,1)\subset[0.9,1.1]$，故 $g(1-u)=1$。而 $C_{gf}(1)=0$。故
$$
J(1)=\int_0^\infty f(u)\,du-\int_0^\infty f(u)\,du=0 .
$$
3. 三项分别积分：
$$
\int_0^\infty C_{fg}(y)dy=\int_0^\infty\!\!\int_0^\infty f(u)g(u+y)\,du\,dy
=\iint_{v>u}f(u)g(v)\,du\,dv,
$$
$$
\int_0^\infty J_0(y)dy=\int_0^\infty\!\!\int_0^y f(u)g(y-u)\,du\,dy
=\iint_{u,w>0}f(u)g(w)\,du\,dw=\Big(\int f\Big)\Big(\int g\Big).
$$
在 $\mathrm{supp}\,f\times\mathrm{supp}\,g$ 上 $u<1/10<4/5<v$，故恒有 $v>u$，于是 $\int_0^\infty C_{fg}=\iint fg=(\int f)(\int g)$；又 $C_{gf}\equiv0$（同第 1 条）；相减得 $\int J=0$。$\square$

#### 4.3.2 双 beta 归约：$K$ 项化为单一 $w$-围道

**Lemma 4.5（$J$ 的 Mellin 变换）** 记 $\tilde J(w)=\int_0^\infty J(y)y^{w-1}dy$。则对 $w=s+z$、$0<\sigma\le1/9$，
$$
\tilde J(w)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(w-s)\,K_-(s,w-s)\,ds ,
\qquad (\Re w=2\sigma),
\tag{4.10}
$$
从而
$$
\Theta_K=\frac1{2\pi i}\int_{(2\sigma)}S_N(w)\tilde J(w)\,dw .
\tag{4.11}
$$

**证明**。**先证 (4.10) 的右边给出 $J$ 的逆 Mellin。** 固定 $y>0$。由 Mellin 反演，
$$
f(u)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)u^{-1/2-s}ds,\qquad
g(v)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_g(z)v^{-1/2-z}dz
$$
（因 $\Phi_f=\sqrt u f$，故 $\tilde\Phi_f(s)=\int f(u)u^{s-1/2}du$，反演给出上式）。代入 (4.9) 的三项，计算内层 $u$-积分，得三个 Beta 恒等式（L-L 9 的 (4.2)，逐项对应）：
$$
\int_0^\infty u^{-1/2-s}(u+y)^{-1/2-z}du=y^{-(s+z)}B(1/2-s,s+z),
\tag{4.12a}
$$
$$
\int_0^\infty u^{-1/2-z}(u+y)^{-1/2-s}du=y^{-(s+z)}B(1/2-z,s+z),
\tag{4.12b}
$$
$$
\int_0^y u^{-1/2-s}(y-u)^{-1/2-z}du=y^{-(s+z)}B(1/2-s,1/2-z).
\tag{4.12c}
$$
（收敛条件 $\Re s,\Re z<1/2$、$\Re(s+z)>0$ 在 $\sigma\le1/9$ 时满足；(4.12c) 同，见 L-L 9 的 L1039–1060。）由 (7.1) 的衰减，三次交换（$(s,z)$ 双重围道积分与 $u$-积分）都绝对收敛。于是
$$
J(y)=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}
\tilde\Phi_f(s)\tilde\Phi_g(z)\,y^{-s-z}\,K_-(s,z)\,ds\,dz
\tag{4.13}
$$
（(4.9) 的三项恰好给出 $K_-$ 的三项，符号为 $+,+,-$）。另一方面，把 (4.10) 的右端对 $y$ 作 Mellin 变换：设 $w=s+z$，围道 $\Re w=2\sigma$，则
$$
\frac1{2\pi i}\int_{(2\sigma)}\Big[\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(w-s)K_-(s,w-s)ds\Big]y^{-w}dw
$$
正是 (4.13)（变量替换 $z=w-s$；方向与归一化由 Fubini 校验）。故 (4.10) 的右端作为 $y$ 的函数等于 $J(y)$；对 $y$ 作 Mellin 变换（$J$ 紧支撑光滑）即得 (4.10)。
**再证 (4.11)**。把 $K_N(s,z)=N^{-s-z}S_N(s+z)K_-(s,z)$ 代入 $\Theta_K$：
$$
\Theta_K=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(z)S_N(s+z)K_-(s,z)\,ds\,dz .
$$
绝对收敛：在乘积围道上 $|S_N|\ll(1+|\Im w|)$（L-L 8 的 (4.6)），$|K_-|\le 2B(1/2-\sigma,2\sigma)+B(1/2-\sigma,1/2-\sigma)$（L-L 9 的 (4.3)），$\tilde\Phi$ 有 (7.1) 的六阶衰减。作变量替换 $w=s+z$，用 Fubini（L-L 12 的同一论证，L2433–2447），得
$$
\Theta_K=\frac1{2\pi i}\int_{(2\sigma)}S_N(w)\Big[\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi_f(s)\tilde\Phi_g(w-s)K_-(s,w-s)ds\Big]dw
=\frac1{2\pi i}\int_{(2\sigma)}S_N(w)\tilde J(w)\,dw . \ \square
$$

#### 4.3.3 移动 $w$-围道：唯一的可能极点被 $J(1)=0$ 消去

**Lemma 4.6（$\Theta_K=0$）** 设 $\tilde J$ 如 (4.10)。则 $\tilde J$ 是整函数，且对 $2\sigma\le\Re w\le3/2$，
$$
|\tilde J(w)|\le C_J(1+|\Im w|)^{-6}.
\tag{4.14}
$$
进而 $\Theta_K=0$。

**证明**。
**(i) 整函数性与衰减**。$J$ 光滑紧支撑于 $(0.7,1.3)\subset(0,\infty)$，故
$$
\tilde J(w)=\int_{0.7}^{1.3}J(y)y^{w-1}dy=\int_{0.7}^{1.3}J(y)e^{(w-1)\log y}dy
$$
是 $w$ 的整函数。作六次分部积分（边界项因 $J$ 在支撑端点处平坦而消失）：
$$
\tilde J(w)=\frac{(-1)^6}{w(w+1)\cdots(w+5)}\int_{0.7}^{1.3}J^{(6)}(y)y^{w+5}dy .
$$
在 $2\sigma\le\Re w\le3/2$ 上，$|y^{w+5}|\le C$（$y\in(0.7,1.3)$），且 $\prod_{j=0}^5|w+j|\ge c(1+|\Im w|)^6$，故 (4.14)。
**(ii) 移动围道**。由 L-L 8（Lemma 4.3），$S_N$ 在 $\Re w>0$ 上亚纯，唯一极点在 $w=1$，为单极点，留数 $N/\varphi(N)$；并且 (4.6) 给出 $|S_N(w)|\ll\frac{N}{\varphi(N)}(1+|\Im w|)$。由 Lemma 4.4 的 3，$\tilde J(1)=\int_0^\infty J(y)dy=0$，故 $S_N(w)\tilde J(w)$ 在 $w=1$ 的奇点可去；在 $\Re w>0$ 内没有其它极点。于是 $S_N\tilde J$ 在 $\Re w>0$ 上全纯。
在矩形 $\{2\sigma\le\Re w\le3/2,\ |\Im w|\le T\}$ 上用 Cauchy 定理：水平边上的积分被 $C_N(1+T)\cdot C_J(1+T)^{-6}=O(T^{-5})$ 控制，$T\to\infty$ 时消失。故
$$
\Theta_K=\frac1{2\pi i}\int_{(3/2)}S_N(w)\tilde J(w)\,dw .
$$
**注**：**跨过的极点是 $w=1$，它可去，留数为零**。若 $\tilde J(1)\ne0$，移动围道将拾取留数 $\frac{N}{\varphi(N)}\tilde J(1)$，$\Theta_K$ 就不为零；所以 $J(1)=0$（或等价地 $\int J=0$）是连续项消失的**核心**。
**(iii) 展开密度级数、termwise 反演**。在 $\Re w=3/2$ 上，$S_N(w)=\sum_{k\ge1}S(kN)k^{-w}$ 绝对收敛（$|S(kN)|\ll\prod_{p\mid kN}(1+\frac1{p-2})\ll\log\log(kN)$，故 $\sum|S(kN)|k^{-3/2}<\infty$）。由 (4.14) 的一致绝对收敛，
$$
\Theta_K=\sum_{k\ge1}S(kN)\cdot\frac1{2\pi i}\int_{(3/2)}\tilde J(w)k^{-w}dw
=\sum_{k\ge1}S(kN)J(k).
$$
最后一步是 Mellin 反演。由 Lemma 4.4 的 1，$J(k)=0$ 对一切整数 $k\ge2$；由 Lemma 4.4 的 2，$J(1)=0$。故 $\Theta_K=0$。$\square$

### 4.4 合并

**Theorem 4.7（枢纽恒等式）** 设 GRH(N)，$b$ 实值光滑支撑于 $(0,N/10)$，$f(u)=b(Nu)$；$g\in C_c^\infty(4/5,6/5)$ 且在 $[9/10,11/10]$ 上 $g\equiv1$。则
$$
\boxed{\ \langle T_Nv_g,v_f\rangle=-\frac{B_N(b)}{N}\ }
\tag{4.15}
$$
即原文的 **(3)**。

**证明**：由 Prop 3.3 与 (4.1)，$\langle T_Nv_g,v_f\rangle=\Theta_P-\Theta_D-\Theta_K$。Lemma 4.2 给 $\Theta_P=-B_N(b)/N$，Lemma 4.3 给 $\Theta_D=0$，Lemma 4.6 给 $\Theta_K=0$。$\square$

---

## 5. Lemma 2.1 的导出

**Theorem 5.1（= 原文 Lemma 2.1）** 设 GRH(N)，$1\le H\le M<N/20$，$b$ 实值光滑，$\mathrm{supp}\,b\subset[M,2M]$ 且含于长度 $H$ 的区间，$\lVert b\rVert_\infty+H\lVert b'\rVert_\infty\le1$。则
$$
|B_N(b)|\ll M\sqrt{N/H}\,\lVert T_N\rVert ,
\tag{5.1}
$$
其中常数只依赖固定的 $g$（及绝对常数）。

**证明**：由 (4.15) 与 $B_N(b)$ 的定义，
$$
|B_N(b)|=N\,|\langle T_Nv_g,v_f\rangle|
\le N\,\lVert T_N\rVert\,\lVert v_f\rVert\,\lVert v_g\rVert
$$
（Cauchy–Schwarz）。由 Corollary 2.6，$\lVert v_g\rVert\ll1$、$\lVert v_f\rVert\le\frac{5e}{2\sqrt{2\pi}}M/\sqrt{NH}$。故
$$
|B_N(b)|\le N\lVert T_N\rVert\cdot C\,M/\sqrt{NH}=O\big(M\sqrt{N/H}\,\lVert T_N\rVert\big). \ \square
$$
**注意**：这里**只**用了 (2.7)（范数公式）、(4.15)（枢纽恒等式）、GRH(N)（经由 Li–Liu 的 Prop 4.5/3.2/3.4 与 P 项围道移动）。$b$ 的非负性**不需要**（它只在 §3 的应用中用到）。

---

## 6. $\Phi_f(u)=u f(u)$ 的笔误：正确版与字面读的后果

### 6.1 正确版

Li–Liu 的伴随权是（L260–262，(2.5)）
$$
\Phi(u)=\sqrt u\,\varphi(u).
$$
因此 Hexagon 用 $f$ 替换 $\varphi$ 时应写
$$
\Phi_f(u)=\sqrt u\,f(u),\qquad
\tilde\Phi_f(s)=\int_0^\infty\sqrt u\,f(u)u^{s-1}du=\int_0^\infty f(u)u^{s-1/2}du .
$$
于是
$$
V_f(u)=\Phi_f(u)-u\Phi_f'(u)=\sqrt u\Big(\frac{f(u)}2-u f'(u)\Big),
\tag{6.1}
$$
**这正是 (2) 的被积函数 $|f/2-uf'|^2$ 的来源**（见 Theorem 2.4 步骤 4）。原文 L93 说 "writing $h(s)=\int e^{sx}A(x)dx$, the functional pairs $A(x)$ with $(\Phi_f-u\Phi_f')(e^{-x}/N)$；Parseval on the two boundary lines gives (2)" —— 只有在 (6.1) 下这句话才成立。

### 6.2 若按字面读 $\Phi_f=uf$

则 $V_f=\Phi_f-u\Phi_f'=uf-(uf+u^2f')=-u^2f'$。逐条后果：

1. **与 (2) 不自洽**。正确的范数公式（把 $|V_f|^2=u^4|f'|^2$ 代入）应为
   $$
   \lVert v_f\rVert^2=\frac1{2\pi}\int_0^\infty(Nu)^{2\alpha}\frac{u^4|f'(u)|^2}{1+(Nu)^{-2\Delta}}\,du ,
   $$
   **不是** $|f/2-uf'|^2$。对 $f(u)=b(Nu)$，$u^4f'^2\approx v^4b'^2/N^2$（$v=Nu$），在 $\mathrm{supp}\,b$ 上积分给
   $$
   \lVert v_f\rVert^2\asymp\frac1N\int_M^{2M}v^{2\alpha}\frac{v^4b'(v)^2}{N^2}dv
   \asymp\frac{M^4}{N^3}\int_M^{2M}b'^2dv\asymp\frac{M^4}{N^3H},
   $$
   即 $\lVert v_f\rVert\asymp M^2/(N^{3/2}H^{1/2})$。与正确版 $\lVert v_f\rVert\asymp M/\sqrt{NH}$ 之比为 $M/N$：字面读让 $\lVert v_f\rVert$ **小了 $M/N$ 倍**（$M\sim N^{1-\delta}$，这是实质差别）。
2. **与 (3) 不自洽**。字面版的泛函 $\ell_f$ 等于用权重 $\tilde f(u)=\sqrt u f(u)$ 的正确泛函（因为 $uf=\sqrt u\cdot\sqrt u f$）。因此按字面读、用真正的 Riesz 向量算出的矩阵元**不是** $-B_N(b)/N$，而是
   $$
   \langle T_Nv_g,v_f\rangle=-\frac1N\sum_{m\ge1}\Lambda(m)\,\tilde b(m)[\Lambda(N-m)-\Lambda(N+m)],
   \qquad \tilde b(m)=\sqrt{m/N}\,b(m),
   $$
   即 $B_N$ 里的 $b$ 被换成 $\sqrt{m/N}\,b$。所以"字面版 (2)"与"字面版 (3)"不能同时成立；写作 $\Phi_f=uf$ 而仍断言 (2)(3) 是**内部矛盾**（两处笔误不能相互抵消）。
3. **一致性检查**。若把 (2) 按字面改而 (3) 保持 $B_N(b)$，则 Lemma 2.1 的导出会得到不同的幂次（$M^2/(N^{3/2}\sqrt H)$ 而非 $M/\sqrt{NH}$），§3 的应用（$|B_N|\gg H$ 推出 $\sqrt N\lVert T_N\rVert\gg(\log N)^D$）不再成立。**结论：必须用 $\Phi_f=\sqrt u f$。**

**旁证**：certify/report.md §1.1–1.2 的独立数值验收（$\langle h,v_f\rangle=\ell_f(h)$ 到 $4.7\times10^{-14}$）只在 $\Phi_f=\sqrt u f$ 下通过；若用 $uf$，$V$ 变成 $-u^2f'$，Riesz 性质与范数都不对。r/hex/a/report.md 的 P2 判决与此一致。

---

## 7. GRH(N) 使用清单

$\mathrm{GRH}(N)$：每个**导子整除 $N$** 的本原 Dirichlet $L$-函数的所有非平凡零点实部为 $1/2$（Li–Liu L111–113, L1259–1261）。

| # | 位置 | 用了什么 | 理由 |
|---|---|---|---|
| G1 | §4.1 Lemma 4.1 | $g_\chi$ 在 $\Re s>0$ 全纯 | 奇特征 $\Rightarrow$ 非主 $\Rightarrow$ $L$ 整；GRH 把非平凡零点放在 $u=1/2$，故 $s=\rho-1/2$ 实部为 0；平凡零点与 Euler 因子零点在 $\Re s<0$ |
| G2 | §4.1(i) 围道移动 | $(\sigma)\to(1)$ 不跨过极点 | G1 的直接推论；**这是 (3) 中 GRH 的核心作用** |
| G3 | §4.1(i) 水平积分消失 | $|g_\chi(\sigma+it)|\ll\log^2N(|t|+2)$ | L-L 5（Lemma 3.4）在 GRH(N) 下证明（零点配对展开 (3.6) 与零计数 (3.5)） |
| G4 | §3.2 与 §4 整条链 | $E_N$ 在 $\Omega$ 上全纯、$T_N$ 自伴 HS | L-L 7（Prop 4.5，依赖 Prop 3.2）与 L-L 2（Prop 5.3）；$P_N$ 的全纯性依赖 G1 |
| G5 | — | **不需要 GRH 的部分** | 范数公式 Theorem 2.4（只用 L-L 1, 11）、J 归约与 $w$-围道移动（只用 L-L 8, 9）、D 项、Cauchy–Schwarz |

**若 GRH 失效的定量后果**：设 $L(u,\chi)$ 有零点 $\rho$，$\Re\rho=\frac12+\delta>0$。则 $g_\chi$ 在 $s_0=\rho-\frac12$（$\Re s_0=\delta$）有极点；把 P 项围道从 $(\sigma)$（$0<\sigma<\delta$）移到 $(1)$ 会拾取留数
$$
\frac1{2\pi i}\oint_{s_0}N^s\tilde\Phi_f(s)g_\chi(s)ds\cdot\frac1{2\pi i}\int_{(\sigma)}N^z\tilde\Phi_g(z)g_{\bar\chi}(z)dz
=N^{s_0}\tilde\Phi_f(s_0)\,\overline{\Big(\cdots\Big)}
$$
于是 (3) 的右端多出 $\sum_{\rho}\cdots$，即 (3) 变成"$P$ 项 = $-B_N/N$ + 零点项"。这正是 Hexagon 摘要中"GRH only at the modulus N"的确切含义：**它用一个模数上的无零点信息，换取恒等式右端无零点项**。

---

## 8. 围道移动与留数清单（回答"跨过哪些极点、留数怎么处理"）

| 移动 | 从哪里到哪里 | 跨过的极点 | 留数/处理 |
|---|---|---|---|
| M0（定义） | $\ell_f$ 的任意内围道 $(\sigma)$，$\sigma\in(\alpha,\beta)$ | 无 | 由 L-L 11 的围道无关性；不涉及极点 |
| M1（Prop 3.3 步骤 4） | $w$-围道上的 $\bar w$ 换成 $z$ | 无（参数化 $t\mapsto-t$ + 共轭恒等式） | $(\sigma)$ 在共轭下不变，仍为向上围道 |
| M2（P 项） | 两条 $(\sigma)$，$0<\sigma\le1/9$，移到 $(1)$ | **GRH(N) 下无极点**（$g_\chi$ 的极点在 $\Re s\le0$，在 $(\sigma)$ 左侧） | **无留数**。若 GRH 失效：在 $s_0=\rho-\frac12$ 有极点，留数如 §7 末；这正是 (3) 需要的 GRH 假设 |
| M3（K 项） | 双围道 $(\sigma)\times(\sigma)$ 收缩到单围道 $(2\sigma)$（$w=s+z$） | 无（Fubini + 变量替换；乘积围道上绝对可积） | 无留数；归一化 $(2\pi i)^{-1}$ 保持 |
| M4（K 项） | $w$ 围道 $(2\sigma)$ 移到 $(3/2)$ | 唯一可能极点是 $w=1$（$S_N$ 的单极点，留数 $N/\varphi(N)$） | **可去**：$\tilde J(1)=\int J=0$（Lemma 4.4.3），故 $S_N\tilde J$ 在 $w=1$ 全纯；**留数 = 0** |
| M5（K 项） | 在 $(3/2)$ 上展开 $S_N$、termwise Mellin 反演 | 无（$\Re w=3/2>1$ 绝对收敛） | 得 $\sum_kS(kN)J(k)$；$J(k)=0$（$k\ge2$ 支撑，$k=1$ 由 $J(1)=0$） |

**唯一"几乎"有留数的地方就是 M4**：$w=1$ 处 $S_N$ 的单极点被 $J$ 的零矩 $\tilde J(1)=0$ 消掉。原文 L118–119 的 "The Mellin transform of $J$ therefore cancels the pole at $w=1$" 就是这个意思；我们把它拆成"$\tilde J$ 整函数 + $\tilde J(1)=0$ + $S_N$ 单极点"三件事。

---

## 9. 数值复算（r/rw/a/check.py）

脚本 r/rw/a/check.py 用 certify/riesz_f.py 的工具做如下复算（$N=194$，$\alpha=\alpha_N=1/\log N\approx0.18983$，$\beta=1/8$；$b$ 为 $C_c^\infty$ bump，$g$ 为 S1 profile：$C_c^\infty(4/5,6/5)$、$[9/10,11/10]$ 上恒 1）：

| 项 | 内容 | 结果 |
|---|---|---|
| C1 | 范数公式 (2) 的 $u$-积分 vs $\tau$-积分（两个不同变量） | $f$: $[3,10]$ 相对差 $2.2\times10^{-16}$；$f$: $[1,9]$ 差 $0$；$g$: 差 $4.0\times10^{-16}$ |
| C2 | Riesz 性质 $\langle h,v_f\rangle=\ell_f(h)$（$\ell_f$ 用真竖围道独立算） | 三个解析高斯：相对差 $4.6,4.7,3.7\times10^{-14}$ |
| C3 | $J(1)=0$、$J(k)=0(k\ge2)$、$\mathrm{supp}\,J$、$\int J=0$ | $J(1)=0$（机器零），$J(2)=J(3)=J(4)=J(10)=0$；$\int C_{fg}=\int f\int g$ 到 $8.7\times10^{-19}$，$\int J_0$ 同；故 $\int J=0$ |
| **C4** | **P 项的算术求值**：$(2/\varphi)\sum_{\chi\ \rm odd}P_\chi^f\overline{P_\chi^g}$ 对 $-B_N(b)/N$ | **$+0.017853952220399$ vs $+0.017853952220399$，差 $5.2\times10^{-17}$**（48 个奇特征，模 97 原根枚举；含 $n>N$ 的项，例如 $n=199$） |
| C5 | Cauchy–Schwarz 条件下界 $\lVert T_N\rVert\ge|B_N|/(N\lVert v_f\rVert\lVert v_g\rVert)$ | $b\in[3,10]$：$0.0136$；$b\in[1,9]$：$0.0456$（$\alpha=\alpha_N$ 下） |

> **C4 的意义**：它是 (3) 中**全部算术内容**（P 项）的独立数值验证，且第一次把"模 $N$ 非本原特征口径 + $n$ 可超过 $N$ 的支撑"这一最容易出错的地方显式检查了（若把 $P_\chi^g$ 的求和限制在 $n<N$，C4 会给出 0 而不是 $-B_N/N$；这正是实现陷阱）。
>
> **与已有数值的关系**：
> * rig/r2/report.md：把 (3) 的 lhs 推到大 $T$，$T=640$ 时 $\mathrm{ratio}=1.0000142$（$|\mathrm{ratio}-1|=1.4\times10^{-5}$，P 部分、旧本原口径）。
> * audit/b/report.md：论文口径下 $P$ 部分两口径精确一致（$P^{\rm paper}_{\rm pred}$ 与 $-B_N/N$ 差 $1.8\times10^{-16}$，$\Delta P_{\rm analytic}=1.5\times10^{-17}$）；并指出 $T=640$ 的旧口径 ratio 在论文口径下应加 $\Delta P/\mathrm{RHS}\approx-8.0\times10^{-5}$，即 $|\mathrm{ratio}-1|\approx6.6\times10^{-5}<10^{-4}$。
> * certify/report.md：$\lVert v_f\rVert^2$ 的 (2) 与 $\tau$-公式一致到 12 位；Riesz 性质验收 $5\times10^{-14}$。
> * 本文件 §9 的 C1/C2 是同一事实的独立重跑；C4 是新的（更直接的）算术验证。

---

## 10. 诚实分级与缺口（最终）

### A. 原论文 Hexagon 已有的
* (2)、(3)、Lemma 2.1 的**陈述**；
* L100–105 的证明路线（"用 Prop 5.4 再生核；$1+s$ 抵消分母；移到实部 1 展开对数导数；奇特征非主、GRH 使移动无极点；Mellin 反演给出 $N^{-1}f(m/N)g(n/N)$；正交性给出同/反剩余类与符号；支撑选 $n=N\pm m$ 且排除对角"）；
* $J(y)$ 的定义、$\int J=0$、$J(1)=0$、$J(k\ge2)=0$ 的断言；
* L125–127 的范数界论证；
* L73 的 $\Phi_f$ **笔误**（本文件修正）。

### B. 外部输入（Li–Liu，未在本文件重证）
§1.3 的十三条。它们是 Li–Liu 论文 §3–§7 的主体。**本文件的"自足"是相对于这十三条的**：读过 §1.3 表格与 Li–Liu 对应页的读者可以独立验证每一步。若要完全不依赖 Li–Liu 章节，需要重写：(a) 条带 Hardy 空间的 Fourier–Laplace 等距；(b) 算子 $T_N$ 的 Hilbert–Schmidt 实现与再生核；(c) $P_N$ 的全纯性、$g_\chi$ 的 GRH 界、$K_N$ 的延拓、$S_N$ 的留数；(d) Prop 7.4 的泛函范数。这超出 60 分钟，但都是 Li–Liu 已写出的内容。

### C. 本文件补出的（相对 Hexagon 原文是新的）
1. Prop 3.3（双权矩阵元；Li–Liu 只有对角情形）。
2. Lemma 4.1–4.2（P 项，含 GRH 使用点、水平消失、正交性、支撑、$g=1$）。
3. Lemma 4.3（D 项为零）。
4. Lemma 4.4–4.6（$J$ 的全部性质、三 beta 归约、$\tilde J$ 的整函数性/衰减、$w=1$ 可去、termwise 反演）。
5. Theorem 2.4 + Corollary 2.6（范数公式与范数界；含显式 Riesz 向量）。
6. §6 笔误的完整后果分析。
7. §7–§8 的 GRH 清单与围道/留数清单。
8. §9 的 C4 数值验证（P 部分精确到 $5\times10^{-17}$）。

### D. 仍是缺口 / 需要
1. **【需要 Li–Liu §3–§7】** 见 B。特别地：Prop 4.5 的全纯性、Lemma 3.4 的竖直界、Lemma 4.3 的留数、Prop 7.4 的泛函范数若被质疑，本文件不能替它们背书。
2. **【需要】** 水平积分消失的替代路线：本文件按 Lemma 3.4（GRH 下一致界）走。若想弱化对 Lemma 3.4 的依赖，可用 Phragmén–Lindelöf 凸性；本文件未写。
3. **【需要】** 原文 L97–99 的 (3) 没有声明对 $f,g$ 的类。本文件把这些写成 §2.1 的显式假设；若实际应用中 $g$ 的过渡带不在 $[0.8,0.9]\cup[1.1,1.2]$，则 $J$ 的支撑/零点结论需重算（但 $J(1)=0$ 只要求 $g=1$ 在 $[9/10,11/10]$，不变）。
4. **【需要】** §3 的应用（$B_N(b)\gg H$ 与 Lemma 2.1 合起来推出 $\sqrt N\lVert T_N\rVert\gg(\log N)^D$）不在本文件；它依赖第二部分（Buchstab/FKGMT/Huxley）。
5. **【说明，非缺口】** 本文件不声称谱假设 (R) 本身被否定；只证明 Hexagon 的第一半在 GRH(N) 下成立（以 Li-Liu 框架为输入）。
6. **【说明】** 数值 C5 是条件性的（依赖 (3) 与 GRH(N)）；且 $\alpha=\alpha_N$ 时 $\lVert v_g\rVert\approx7.3$、$\lVert v_f\rVert$ 小，故下界 $0.0136$（$b\in[3,10]$）远小于 (R) 的门槛；这与 Hexagon 的渐近论证不矛盾（它只给 $\sqrt N\lVert T_N\rVert$ 的任意固定对数幂）。

---

## 附录 A：本文件用到的初等恒等式汇总

1. **Mellin 反演**（Li–Liu (2.7)）：对 $\Phi\in C_c^\infty(0,\infty)$，$\Phi(x)=\frac1{2\pi i}\int_{(\sigma)}\tilde\Phi(s)x^{-s}ds$，$\tilde\Phi(s)=\int_0^\infty\Phi(u)u^{s-1}du$。
2. **分部积分**：$V=\Phi-u\Phi'\ \Rightarrow\ \tilde V(s)=(1+s)\tilde\Phi(s)$。
3. **Beta 积分**（L-L 9 (4.2)）：三个恒等式 (4.12a–c)。
4. **$K_-$ 的 Gamma 因子分解**（L-L 9 (4.4)）：$K_-(s,z)=2^{1-w}\Gamma(w)\cos(\pi w/2)X_1(s)X_1(z)$，$w=s+z$（仅在需要把 $K_N$ 写成 (2.12) 形式时用）。
5. **正交性**（Li–Liu (2.1)）：(4.7)。
6. **范数公式的两种变量**：(2.7) 的 $u$-积分与 $\frac1{2\pi}\int|V_w(e^{-\tau}/N)|^2/w_{H,N}(\tau)d\tau$ 相等（Theorem 2.4 步骤 4）。

## 附录 B：与原文行号的对应

| 原文（falsify/hexagon.txt） | 本文件 |
|---|---|
| L57–61 $B_N$ 定义 | §0.1, §4.1(iv) |
| L66–69 Lemma 2.1 | Theorem 5.1 |
| L73 $\Phi_f(u)=uf(u)$ | §6（修正为 $\sqrt u f$） |
| L75–83 泛函 $\ell_f$/围道 | §2.2 (2.4) |
| L85–96 范数公式 (2) | Theorem 2.4 (2.7) |
| L97–99 恒等式 (3) | Theorem 4.7 (4.15) |
| L100–105 证明骨架 | §3.2（Prop 3.3）+ §4.1（Lemma 4.2）+ §4.3 |
| L106–124 $J(y)$ 与连续项 | §4.3（Lemma 4.4–4.6） |
| L125–127 范数界 | Corollary 2.6 + Theorem 5.1 |
