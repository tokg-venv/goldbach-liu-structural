# r/rw/b — Hexagon 2611.00788v1 算术部分的重写与严格化

**日期**：2026-11-24　**执行**：rw-b（task-35）　**对象**：Yilin Liu, *Failure of the Li–Liu spectral hypothesis R under Dirichlet GRH*, Hexagon:2611.00788v1（本地 `falsify/hexagon.txt`，264 行）
**范围**：原稿 §3（L130–L173）+ Thm 1.1 的证明（L175–L243）的算术部分；**不重做** §2（Lemma 2.1、范数公式 (2)、恒等式 (3)）——那部分由 rw-a（task-34，`r/rw/a/report.md`）负责。本文件按"输入 A"引用它，用量最少、可核对。
**前置核查**：hex-a 的逐行判决 `r/hex/a/report.md`（task-30）。它已从 arXiv:1412.5029v3 原页 32–33 逐字核对 FKGMT (7.2)/Cor. 6，从 JNT 260 (2024) p.122 核对 Fan (1.3)。本文件**重新组织**这些引用条件（§1.2、§3.1），并补上它指出的唯一实质缺口（§9）与阈值问题（§12）。
**数值**：Buchstab 函数的自算（`r/rw/b/omega.py`，mpmath 140 位、Chebyshev 60 次/区间）见 §12 与附录 A。

**分级约定**：【已证】= 本文件内完整写出、可逐行验证的；【引用·已核】= 依赖外部定理且引用条件已逐条核对（hex-a 取到原文；本文件复核条件相容性）；【补证】= 原稿省略、本文件补出的步骤；【数值】= 本次自算；【非有效】= 证明给出存在性但给不出可计算常数/阈值。

---

## 0. 结论摘要

1. **原稿 §3 + Thm 1.1 证明的算术链是对的**。本文件把它重写成自足的定理—引理结构：
   \[
   \text{FKGMT 例外素数}\;\Rightarrow\; Q \text{ 与 (4)};\qquad \text{Fan Buchstab}\;\Rightarrow\; (5);
   \]
   \[
   \sum_a S_a=\frac{MH}{\log z}\bigl(\omega(u)-\omega(u+1)+o(1)\bigr);\qquad
   \exists\text{ 偶 }a:\ S_a\gg \frac{H}{\log z};\qquad
   \frac1K\sum_{N\in A}B_N(b_a)\gg H .
   \]
2. **hex-a 指出的唯一实质缺口**（原 L234 "the sum with $\Lambda(N-m)$ alone has weight $\gg H$"）在本文件 §9 补全：需要也不能换成"$A_+$ 可忽略"，而只需 **$A_+\ge 0$**（$b_a=wv\ge0,\ \Lambda\ge0$），于是 $A_-\ge A_--A_+=B_N\gg H$。【补证】
3. **原稿一句带过的两处**本文件写全：(i) $\sum_a S_a$ 的**两项分别**计算（§6；$T_1=M\cdot\frac{H}{\log z}\omega(u)$、$T_2=\frac H2\cdot\frac{2M}{\log z}\omega(u+1)$，以及全部误差账本）；(ii) 鸽笼与"取偶 $a$"（§7）。$\sum_a S_a$ 的推导中**两个组合换序恒等式**是关键，见 (6.a)、(6.b)。
4. **"Such $u$ occur arbitrarily far out"（原 L178–181）**本文件给出严格证明（引理 2.2）：若 $\omega(t)\le\omega(t+1)$ 最终成立，则由 Buchstab 方程知 $\omega$ 尾部常值，再用积分形式（"向后传播"）推回 $(1,2)$ 与 $\omega(t)=1/t$ 矛盾。【已证】
5. **阈值问题是真实的，且可严格证明"至少是双指数"**：$c(u)=\omega(u)-\omega(u+1)$ 超指数小；已知文献只给上界 $|\omega(u)-e^{-\gamma}|\ll u^{-u/2}$，**没有正下界**。原证明的"充分大 $X$"因此是【非有效】的（无上界）。但用这个**上界**可以严格推出阈值的**下界**：对 $D=2,\varepsilon=1/2$ 需 $u\ge50$，$\log\log X\gtrsim u^{u/2}=3\cdot10^{42}$，即 $X\ge\exp(\exp(10^{42}))$（§12.3 (12.7)）。再用我们的数值拟合 $|c(u)|\approx e^{-1.205\,u\log u-4.04}$（$u\le28$）外推，真实门限很可能还要大 $10^{60}$ 倍量级（$\varepsilon=1/2$ 时 $\log\log X\gtrsim10^{105}$；$\varepsilon=0.1$ 时 $\gtrsim10^{699}$，§12.3 (12.8)）。定理真值不受影响（$u$ 一旦固定，$X$ 门限有限），但该结果对现实范围内的 $N$ **没有内容**。
6. **诚实声明**：Maier [6]、Granville–Soundararajan [3]、Pandey–Woo [7] 三个引用**不承担任何证明作用**（§1.3）；原稿 L73 的 $\Phi_f=uf(u)$ 笔误属于第一部分，不在本文件范围（rw-a 已修正）。凡本文件补不出的步骤，在 §11.3 集中列出并标注。

---

## 1. 输入、记号与外部定理

### 1.1 两个输入（来自第一部分与 Li–Liu）

**输入 A（Lemma 2.1，rw-a 负责证明）**：设 $N>e^{10}$ 且 $N$ 为偶数，$1\le H\le M<N/20$，$b$ 为实光滑函数，满足
\[
\operatorname{supp} b\subset[M,2M]\ \text{ 且 }\ \operatorname{supp} b \text{ 含于某个长度 }H\text{ 的区间},\qquad
\|b\|_\infty+H\|b'\|_\infty\le 1 .
\tag{1.1}
\]
在 GRH($N$) 下（即模 $N$ 的所有本原 Dirichlet $L$-函数的零点实部为 $1/2$，含 $\zeta$），令
\[
B_N(b)=\sum_{\substack{1\le m<N\\ (m,N)=1}}\Lambda(m)\,b(m)\bigl\{\Lambda(N-m)-\Lambda(N+m)\bigr\},
\tag{1.2}
\]
则
\[
|B_N(b)|\ \ll\ M\sqrt{N/H}\ \|T_N\| .
\tag{1.3}
\]
（证明链：恒等式 $\langle T_Nv_g,v_f\rangle=-B_N(b)/N$（原 (3)）+ 范数公式（原 (2)）$\|v_f\|\ll M/\sqrt{NH}$、$\|v_g\|\ll1$ + Cauchy–Schwarz；由 `r/rw/a/report.md` 给出。本文件只使用 (1.3)，不再进入算子理论。）

**输入 B（Li–Liu 定理 6.1）**：假设 $\mathbf R$ 在 $N$ 处成立等价于
\[
\sqrt N\,\|T_N\|\ \le\ (\log N)^{3/2}\sqrt{S(N)},\qquad
S(N)=2\prod_{p>2}\Bigl(1-\frac1{(p-1)^2}\Bigr)\prod_{\substack{p\mid N\\ p>2}}\frac{p-1}{p-2}.
\tag{1.4}
\]
（Li–Liu 原文：$\delta_N=S(N)(\log N)^{3/2}/N$，Thm 6.1：$\mathbf R(N)\iff\|T_N\|\le\delta_N$；已由 hex-a 对 `liu-goldbach.txt` L142–143、L1772–1776 核对。）

### 1.2 外部定理（完整引用条件）

**[T1] FKGMT**（K. Ford, B. Green, S. Konyagin, J. Maynard, T. Tao, *Long gaps between primes*, J. Amer. Math. Soc. 31 (2018) 65–105；arXiv:1412.5029v3，§7，pp. 32–33）。以下两条按 hex-a 从原页逐字核对后的表述引用：

- **Cor. 6**：存在绝对常数 $c_0'>0$，使得对每个 $Q\ge100$ 存在 $B_Q\in\{1\}\cup\{\text{素数}\}$，$B_Q\ge c_0'\log_2 Q$，且所有模 $q\le Q$、$(q,B_Q)=1$ 的本原特征 $\chi$ 满足零自由区
  \[
  \beta<1-\frac{c_1}{\log(Q(1+|t|))}\qquad(\rho=\beta+i t\ \text{为}\ L(s,\chi)\ \text{的零点}),
  \tag{1.5}
  \]
  其中 $c_1>0$ 绝对，$\log_2=\log\log$。（证明走 Landau–Page，不用 Siegel/Bombieri–Vinogradov，故对每个 $x$ 有效。）
- **(7.2)**：存在绝对常数 $c_2>0$，使得对每个 $x\ge x_0$，取 $B=B_{\exp(2c_2\sqrt{\log x})}$（Cor. 6 给的那个数），则对一切
  \[
  1<q<e^{2c_2\sqrt{\log x}},\qquad (q,B)=1,\qquad z\le x\log^4 x,
  \tag{1.6}
  \]
  有
  \[
  \frac1{\varphi(q)}\sum_{\chi\bmod q}^{*}\bigl|\psi(z,\chi)\bigr|\ \ll\ x\,e^{-3c_2\sqrt{\log x}},
  \tag{1.7}
  \]
  $\sum^*$ 只对本原特征，$\psi(z,\chi)=\sum_{n\le z}\chi(n)\Lambda(n)$，常数绝对、对每个 $x$ 一致。

**[T2] Fan**（K. Fan, *Numerically explicit estimates for the distribution of rough numbers*, J. Number Theory 260 (2024) 120–150, (1.3)，p.122）：
\[
\Phi(x,y)=\#\{1\le n\le x:(n,P(y))=1\}=\frac{x}{\log y}\Bigl(\omega\Bigl(\frac{\log x}{\log y}\Bigr)+O\Bigl(\frac1{\log y}\Bigr)\Bigr),
\qquad \text{对 }2\le y\le\sqrt x \text{ 一致},
\tag{1.8}
\]
其中 $P(y)=\prod_{p\le y}p$，$\omega$ 为 Buchstab 函数；常数绝对。（Fan 注明源于 Tenenbaum《Introduction to Analytic and Probabilistic Number Theory》Thm III.6.4；并引 Cor. III.6.5：$\omega(u)=e^{-\gamma}+O(u^{-u/2})$。）

**[T3] Huxley**（M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. 15 (1971/72) 164–170）：对每个 $\eta>0$，存在 $x_\eta$，当 $x\ge x_\eta$ 时，对一切 $x^{7/12+\eta}\le h\le x^{\,1-\eta}$，
\[
\bigl|\psi(x+h)-\psi(x)-h\bigr|\le \eta\, h .
\tag{1.9}
\]
（标准形式"$h\ge x^{7/12+\eta}\Rightarrow\psi(x+h)-\psi(x)\sim h$"。本文件只用在 $x\asymp M$、$h\asymp H\gg M^{4/5}$ 处。）

**[T4] Mertens 第三定理 / PNT**：$\prod_{p\le y}(1-1/p)^{-1}=e^{\gamma}\log y\,(1+o(1))$；$\psi(y)=y+O(y e^{-c\sqrt{\log y}})$。仅此二条经典结果。

### 1.3 装饰性引用声明

原稿引言 [3][6][7]（Granville–Soundararajan, Maier, Pandey–Woo）**在证明中一次也没有被引用**。§3–§4 实际只用到 [T1]（FKGMT 例外素数）、[T2]（Fan–Buchstab）、[T3]（Huxley 短区间）、[T4]（Mertens/PNT）。Maier 矩阵法只是"思想同源"（矩阵 $b_a(m)$ 的行列结构），不承担任何引理。**若要把本文当成可引用文献，应删除暗示"使用 Maier 定理"的措辞。**

### 1.4 参数表（全文固定）

设 $D>0$、$0<\varepsilon<1$ 给定（$D$ 是定理中的目标幂次）。
\[
L=\log X,\quad d=\frac{\varepsilon}{3},\quad z=L^{d},\quad P=\prod_{p\le z}p,\quad
H=z^{u},\quad M=zH=z^{u+1},
\tag{1.10}
\]
其中 $u>4$ 是 §2 选定的常数（依赖 $D,\varepsilon$，不依赖 $X$）。再有 $Q\mid P$ 为 §3 构造的偶除数，$a$ 为 §7 选定的偶整数。$w,v\in C_c^\infty(1,2)$ 非负、$\int w=\int v=1$（固定，例如取同一函数），
\[
b_a(m)=w(m/M)\,v\bigl((m-a)/H\bigr),\qquad
S_a=\sum_{m\ \mathrm{odd}}\Lambda(m)b_a(m)\bigl\{\mathbf 1_{(a-m,Q)=1}-\mathbf 1_{(a+m,Q)=1}\bigr\}.
\tag{1.11}
\]
$\mathbf 1_{(\cdot,\cdot)=1}$ 表示 $\gcd=1$ 的示性函数。以下所有 $O,\ll,\gg$ 的常数可依赖 $D,\varepsilon$（因而依赖 $u$），但**绝不依赖 $X$**；凡依赖 $u$ 的关键常数一律显式写出。

**全部结论在 $X\ge X_0(D,\varepsilon)$ 时成立**；$X_0$ 的非有效性与量级在 §11–§12 讨论。

---

## 2. 准备：Buchstab 函数与振荡引理

### 2.1 定义与基本性质

**定义 2.1**（Buchstab 函数）：$\omega:[1,\infty)\to\mathbb R$ 由
\[
\omega(u)=\frac1u\ \ (1\le u\le2),\qquad
u\,\omega(u)=1+\int_1^{u-1}\omega(s)\,ds\ \ (u>2)
\tag{2.1}
\]
定义。（与标准定义 $(u\omega(u))'=\omega(u-1)\ (u>2)$ 等价：在 $u=2$ 处 $2\omega(2)=1$，两边对 $u$ 求导即得。）它是 Fan (1.8) 中的函数。

**引理 2.1**（基本性质）：$\omega$ 在 $[1,\infty)$ 连续，在 $(2,\infty)$ 上 $C^1$（事实上在 $(2,\infty)$ 上光滑），且满足
\[
u\,\omega(u)=1+\int_1^{u-1}\omega(s)\,ds\qquad(u\ge2).
\tag{2.2}
\]
**证明**：$u\in(2,3]$ 时由 (2.1) 右端可算，且 $u\downarrow2$ 时极限为 $(1+0)/2=1/2=\omega(2)$，故连续；归纳地对每个 $u$ 有 $\omega(u)$ 由 $1+\int_1^{u-1}\omega$ 除以 $u$ 给出，右端是连续（乃至 $C^1$）函数，故 $\omega$ 在 $(2,\infty)$ 上连续可微，逐段归纳得光滑。(2.2) 即 (2.1)。∎

（注：$\omega$ 在 $u=2$ 处只有 $C^0$：左导数 $-1/4$、右导数 $(1-1/2)/2=1/4$；这不妨碍下文，只用到连续性与 (2.2)。）

### 2.2 振荡引理（把原稿 "Such $u$ occur arbitrarily far out" 写严）

**引理 2.2**（原稿 L179–181 的严格化）：对任意 $T\ge1$，存在 $u>T$ 使
\[
\omega(u)>\omega(u+1).
\tag{2.3}
\]
**证明**：反设存在 $T_0\ge1$ 使 $\omega(t)\le\omega(t+1)$ 对一切 $t\ge T_0$ 成立。取 $T_1\ge\max(T_0,3)$。

(i) **尾部单调**：由假设，$\omega$ 在 $[T_0,\infty)$ 上非减。对 $u\ge T_1+1$，在 (2.1) 的微分形式 $u\omega'(u)=\omega(u-1)-\omega(u)$ 中，$u-1\ge T_0$，故 $\omega(u-1)\le\omega(u)$，即 $\omega'(u)\le0$。于是 $\omega$ 在 $[T_1+1,\infty)$ 上非增。非减又非增 ⇒ $\omega$ 在 $[T_1+1,\infty)$ 恒等于某常数 $c$。

(ii) **向后传播到 $(1,2)$**：对 $u\in[T_1+1,T_1+2]$ 用 (2.2)：$c\,u=1+\int_1^{u-1}\omega$。右端作为 $u$ 的函数可微（被积函数连续），求导得
\[
c=\omega(u-1),\qquad u\in(T_1+1,T_1+2),
\]
即 $\omega\equiv c$ 在 $(T_1,T_1+1)$ 上；由连续性，$\omega\equiv c$ 在 $[T_1,T_1+1]$ 上。再对 $u\in[T_1,T_1+1]$ 重复同一论证（注意 (2.2) 对一切 $u\ge2$ 成立，$T_1\ge3>2$），得 $\omega\equiv c$ 在 $[T_1-1,T_1]$ 上。逐段下降，最终 $\omega\equiv c$ 在 $(1,2)$ 上。但 $(1,2)$ 上 $\omega(u)=1/u$ 不是常数：矛盾。∎

**推论 2.3**（选定 $u$）：$u$ 可取为满足
\[
u>\max\Bigl(4,\ 2+\frac{2(D+2)}{d}\Bigr)\qquad\text{且}\qquad \omega(u)>\omega(u+1)
\tag{2.4}
\]
的常数。记 $c(u):=\omega(u)-\omega(u+1)>0$。

**证明**：由引理 2.2，满足第二式的 $u$ 无界；取足够大者即满足第一式（$2+2(D+2)/d$ 是有限常数）。再由 $u>4>2$ 保证 Fan (1.8) 用于 $v=u$ 与 $v=u+1$ 时 $v>4>2$（见 §5）。∎

**重要注记 2.4（非有效性）**：推论 2.3 只给存在性，**没有给出 $u$ 的可计算方法**，也没有给出 $c(u)$ 的正下界。这对定理的"存在 $C(D,\varepsilon)$"是允许的（$u$ 只依赖 $D,\varepsilon$），但使常数与"充分大 $X$"不可计算。定量后果见 §12。

---

## 3. 模数 $Q$ 与 FKGMT 例外素数

### 3.1 构造

取
\[
Q_0=\bigl\lfloor e^{2c_2\sqrt L}\bigr\rfloor\qquad(\text{注意 }L=\log X,\ \text{故这是 }x=X\text{ 时 (1.6) 的上界}),
\]
由 Cor. 6（取 $Q=Q_0$）得 $B=B_{Q_0}\in\{1\}\cup\{\text{素数}\}$，$B\ge c_0'\log_2 Q_0$。令
\[
\ell:=B,\qquad Q:=\frac{P}{(P,\ell)}\quad(P\text{ 见 (1.10)}).
\tag{3.1}
\]

**引理 3.1**（$Q$ 的性质）：对充分大的 $X$，
\[
\text{(i)}\quad Q\mid P,\ \ \text{(ii)}\ Q\text{ 为偶数},\ \ \text{(iii)}\ (Q,\ell)=1,\ \ \text{(iv)}\ \log Q\le \theta(z)=z+o(z),\ \ \text{(v)}\ Q<Q_0 .
\tag{3.2}
\]
且
\[
\frac{Q}{\varphi(Q)}=\prod_{p\mid Q}\Bigl(1-\frac1p\Bigr)^{-1}\asymp \log z,
\qquad \text{更精确地 } \frac{Q}{\varphi(Q)}=e^{\gamma}\log z\,(1+o(1)).
\tag{3.3}
\]
**证明**：(i) 显然。(ii) $P$ 为偶；由 $B\ge c_0'\log_2 Q_0\to\infty$，对充分大 $X$ 有 $B>2$，故 $\ell>2$ 为奇素数（或 $\ell=1$），于是 $2\mid Q$。(iii) 若 $\ell=1$ 显然；若 $\ell$ 素，$P$ 平方自由且含 $\ell$ 一次，$Q=P/\ell$ 不含 $\ell$。(iv) $\log P=\theta(z)=z+o(z)$（PNT），而 $\log Q\le\log P$。(v) 由 (iv)，$\log Q\le z+o(z)=L^{d}+o(L^d)<2c_2\sqrt L$（因 $d=\varepsilon/3<1/2$），故 $Q<Q_0$。(3.3)：由 (i)，$Q$ 为 $P$ 的偶除数；Mertens [T4]：
$\prod_{p\le z}(1-1/p)^{-1}=e^\gamma\log z(1+o(1))$；去掉因子 $\ell$（若 $\ell\le z$）只乘 $(1-1/\ell)$ 或 $1$；$\ell\to\infty$ ⇒ 误差 $o(1)$。∎

### 3.2 FKGMT 条件逐条核对（这是原稿最"重"的外部输入）

本文件将在**引理 4.1** 的证明中对每个 $q=r\mid Q$、$r>1$ 使用 (1.7)。逐条核对 (1.6)：

| (1.6) 的条件 | 我们的对象 | 核对 |
|---|---|---|
| $x\ge x_0$ | $x=X$ | 取 $X$ 充分大 ✓ |
| $1<q<e^{2c_2\sqrt{\log x}}=Q_0$ | $q=r$，$1<r\mid Q$ | $r\le Q<Q_0$（引理 3.1(v)）✓ |
| $(q,B)=1$，$B=B_{Q_0}$ | $(r,\ell)=1$ | $r\mid Q$、$(Q,\ell)=1$（引理 3.1(iii)）✓ |
| $z\le x\log^4 x$（此处 $z$ 是 (1.7) 的求和上限） | 求和上限 $y\in[X/2,3X]$ | $y\le3X\le X\log^4 X$（$\log X\ge3^{1/4}$）✓ |
| $B\gg\log_2 Q$ 只在 Cor. 6 内部用 | 我们只需 $\ell\to\infty$ | $\ell\gg\log_2 Q_0=\log(2c_2\sqrt L)\asymp\log\log X\to\infty$ ✓ |

**注 3.2**：Cor. 6 与 (7.2) 的机制是 Landau–Page 例外零点：它给出**单个模数** $q$（只要 $q$ 与例外数 $B$ 互素）上的 PNT-in-AP，模数范围可到 $e^{2c_2\sqrt{\log x}}$，误差为 $xe^{-3c_2\sqrt{\log x}}$。这正是原稿能在 $Q\approx e^{z}$、$z=o(\sqrt L)$ 上使用它的原因：**单模数**的 PNT-in-AP 在无条件下只在 $q\le(\log x)^{A}$ 或平均意义（Bombieri–Vinogradov）下已知；而 BV 是"对 $q\le Q$ 求和"的平均型结果，无法把误差落到一个指定的大模数 $Q$ 上。FKGMT 的例外素数构造恰好提供了这个缺失的"去掉一个例外模数后的单模数"信息。这里只需引用，不重证。【引用·已核】

---

## 4. 引理 (4)：AP 中的素数平均

**引理 4.1（原 (4) 的严格版）**：设 $Q$ 如 (3.1)。则存在绝对常数 $c_3>0$，使得对一切 $X/2\le y\le3X$、一切 $(r,Q)=1$，
\[
\sum_{\substack{n\le y\\ n\equiv r\ (\mathrm{mod}\ Q)}}\Lambda(n)
=\frac{y}{\varphi(Q)}+O\bigl(Xe^{-c_3\sqrt L}\bigr).
\tag{4.1}
\]
**证明**：分三步。

**4.1 principal 特征。** 对 $(r,Q)=1$，用特征正交性：
\[
\psi(y;Q,r):=\sum_{\substack{n\le y\\ n\equiv r\,(Q)}}\Lambda(n)
=\frac1{\varphi(Q)}\sum_{\chi\bmod Q}\overline{\chi(r)}\,\psi(y,\chi),
\qquad \psi(y,\chi)=\sum_{n\le y}\chi(n)\Lambda(n).
\tag{4.2}
\]
principal 项：$\psi(y,\chi_0)=\sum_{n\le y,(n,Q)=1}\Lambda(n)=y+O\bigl(\sum_{p\mid Q}\log y\bigr)+O\bigl(ye^{-c\sqrt{\log y}}\bigr)$。这里 $\sum_{p\mid Q}\log y\le \pi(z)\log y\ll zL/\log z$；由 $z=L^d$ 得 $zL/\log z\ll Xe^{-c_3\sqrt L}$。故
\[
\frac{\psi(y,\chi_0)}{\varphi(Q)}=\frac{y}{\varphi(Q)}+O\bigl(Xe^{-c_3\sqrt L}\bigr).
\tag{4.3}
\]

**4.2 非 principal：化为本原特征。** 设 $\chi\bmod Q$ 非 principal，其导子为 $r'>1$、$r'\mid Q$，$\chi$ 由本原 $\chi'\bmod r'$ 诱导。则
\[
\psi(y,\chi)=\psi(y,\chi')-\sum_{p\mid Q}\ \sum_{\substack{j\ge1\\ p^j\le y}}\chi'(p^j)\log p ,
\tag{4.4}
\]
因为 $\chi(n)=0$ 当 $(n,Q)>1$，而 $(n,Q)>1,\Lambda(n)\ne0$ 迫使 $n=p^j,p\mid Q$（且此时 $p\nmid r'$，$\chi'(p^j)\ne0$）。尾项绝对值 $\le\sum_{p\mid Q}\log y\ll zL/\log z$，与 $\chi$ 无关；共 $\varphi(Q)$ 个非 principal $\chi$，除以 $\varphi(Q)$ 后总代价 $O(zL/\log z)\ll Xe^{-c_3\sqrt L}$。

**4.3 本原特征求和。** 对 $r'\mid Q$、$r'>1$：由 $r'\le Q<Q_0<e^{2c_2\sqrt L}$ 及 $(r',\ell)=1$，(1.6) 全部满足，故 (1.7)（取 $x=X$、$z=y$）给出
\[
\sum_{\chi'\bmod r'}^{*}\bigl|\psi(y,\chi')\bigr|\ \ll\ \varphi(r')\,X\,e^{-3c_2\sqrt L}.
\]
对 $r'\mid Q$ 求和，并用恒等式 $\sum_{r\mid Q}\varphi(r)=Q$（$Q$ 平方自由，由 $Q\mid P$）：
\[
\sum_{\substack{r'\mid Q\\ r'>1}}\ \sum_{\chi'\bmod r'}^{*}\bigl|\psi(y,\chi')\bigr|
\ \ll\ \Bigl(\sum_{r'\mid Q}\varphi(r')\Bigr)X e^{-3c_2\sqrt L}
= QXe^{-3c_2\sqrt L}.
\tag{4.5}
\]
代入 (4.2) 并除以 $\varphi(Q)$，用 (3.3)：
\[
\frac{Q}{\varphi(Q)}Xe^{-3c_2\sqrt L}\le C\log z\cdot Xe^{-3c_2\sqrt L}\ll Xe^{-2c_2\sqrt L}
\tag{4.6}
\]
（因 $\log z=d\log L=o(\sqrt L)$）。合并 (4.3)、(4.6) 与 4.2 的尾项，取 $c_3=\min(2c_2,c)$ 即得 (4.1)。∎

**注 4.2（误差里的"非单位类"）**：引理 4.1 只对 $(r,Q)=1$ 陈述。§8 会用到：若 $(r,Q)>1$，则
\[
\sum_{\substack{n\le y\\ n\equiv r\,(Q)}}\Lambda(n)\ \le\ \sum_{p\mid Q}\sum_{j\ge1}\log p\ \ll\ \frac{zL}{\log z}\ =\ o\bigl(Xe^{-c_3\sqrt L}\bigr),
\tag{4.7}
\]
因为此时 $\Lambda(n)\ne0$ 迫使 $n=p^j$、$p\mid(r,Q)$，而 $p\mid Q\le P$。这正是原稿"这个因子被指数误差吸收"的严格内容。【补证】

---

## 5. 引理 (5)：Buchstab 加权和

**引理 5.1（原 (5) 的严格版）**：固定 $v_0>4$、$c_0>0$ 与 $W\in C_c^\infty(0,\infty)$，令 $Y=c_0z^{v_0}$。则
\[
\sum_{\substack{n\ge1\\(n,Q)=1}}W\Bigl(\frac nY\Bigr)
=\frac{Y}{\log z}\Bigl(\omega(v_0)\int_0^\infty W(t)\,dt+o(1)\Bigr),
\qquad (z\to\infty),
\tag{5.1}
\]
其中 $o(1)$ 对固定的有限函数族 $\{W\}$ 一致。并且 (3.3) 成立。（本文件只用 $(v_0,W)\in\{(u,v),(u+1,w)\}$ 与等价的平移形式。）

**证明**：记 $\Phi(t,z)=\#\{1\le n\le t:(n,P(z))=1\}$，$P(z)=P$。

**(a) $Q=P$ 的情形。** 由 $W\in C_c^\infty(0,\infty)$ 支撑于某 $[c_4,c_5]\subset(0,\infty)$，
\[
\sum_{(n,P)=1}W\Bigl(\frac nY\Bigr)=\int_0^\infty W\Bigl(\frac tY\Bigr)d\Phi(t,z)
=-\int_0^\infty \Phi(Ys,z)\,W'(s)\,ds
\]
（分部求和，边界项为 $0$；第二式换元 $t=Ys$）。由 (1.8)，对 $s\in[c_4,c_5]$：
\[
\Phi(Ys,z)=\frac{Ys}{\log z}\Bigl(\omega\Bigl(\frac{\log(Ys)}{\log z}\Bigr)+O\Bigl(\frac1{\log z}\Bigr)\Bigr).
\]
这里 $\log(Ys)/\log z=v_0+\log(c_0s)/\log z=v_0+O(1/\log z)$，且 $Y\ge c_0 z^{v_0}$、$z\le\sqrt Y$（因 $v_0>4\ge2$ 且 $Y\gg z^{v_0}$）满足 (1.8) 的条件；$\omega$ 连续（引理 2.1）⇒ $\omega(v_0+O(1/\log z))=\omega(v_0)+o(1)$，对 $s\in[c_4,c_5]$ 一致。于是
\[
\sum_{(n,P)=1}W\Bigl(\frac nY\Bigr)
=-\frac{Y}{\log z}\Bigl(\omega(v_0)+o(1)\Bigr)\int_0^\infty sW'(s)\,ds
=\frac{Y}{\log z}\Bigl(\omega(v_0)\int_0^\infty W+o(1)\Bigr),
\tag{5.2}
\]
因为 $\int_0^\infty(-sW'(s))ds=\int_0^\infty W(s)ds$（分部积分）。【已证】

**(b) 去掉 $\ell$：$Q=P/(P,\ell)$ 的情形。** 若 $\ell=1$ 则 $Q=P$ 回到 (a)。设 $\ell>z$，则 $(P,\ell)=1$、$Q=P$，也回到 (a)。故设 $\ell\le z$ 为素数。注意（$P$ 平方自由、$\ell\mid P$）
\[
\{n\ge1:(n,Q)=1\}=\{\ell^j m:\ j\ge0,\ (m,P)=1\}
\]
（$\ell^j m$ 与 $Q$ 互素当且仅当 $\ell\nmid m$ 且 $(m,P/\ell)=1$，而 $(m,P)=1$ 同时保证这两点并且 $j$ 任意；反之若 $(n,Q)=1$ 且 $\ell\mid n$，写出 $n=\ell^j m,\ell\nmid m$，则 $(m,P)=1$）。于是
\[
\sum_{(n,Q)=1}W\Bigl(\frac nY\Bigr)
=\sum_{j\ge0}\ \sum_{\substack{m\ge1\\(m,P)=1}}W\Bigl(\frac{\ell^j m}{Y}\Bigr)
=\underbrace{\sum_{(m,P)=1}W\Bigl(\frac mY\Bigr)}_{(\mathrm{a})\ \text{的主项}}+R,
\tag{5.3}
\]
其中 $|R|\le\sum_{j\ge1}\sum_{(m,P)=1}\bigl|W\bigl(\frac{\ell^jm}{Y}\bigr)\bigr|\le \|W\|_\infty\sum_{j\ge1}\Phi(Y/\ell^j,z)$。分两段：
- $\ell^j\le\sqrt Y$：则 $t:=Y/\ell^j\ge\sqrt Y=z^{v_0/2}\ge z^2$（$v_0>4$），由 (1.8) 得 $\Phi(t,z)\ll t/\log z$。故这段 $\ll\frac{Y}{\log z}\sum_{j\ge1}\ell^{-j}\ll\frac{Y}{\ell\log z}$。
- $\ell^j>\sqrt Y$：用平凡界 $\Phi(t,z)\le t$，这段 $\le Y\sum_{\ell^j>\sqrt Y}\ell^{-j}\ll\sqrt Y$。
于是
\[
R\ll \frac{Y}{\ell\log z}+\sqrt Y=o\Bigl(\frac{Y}{\log z}\Bigr),
\tag{5.4}
\]
因为 $\ell\to\infty$（引理 3.1）使第一项为 $o(Y/\log z)$，而 $\sqrt Y=z^{v_0/2}\ll z^{v_0}/\log z=Y/\log z$（$v_0>2$）。代回 (5.3)(5.2) 即得 (5.1)。【已证】

**(c) (3.3)** 已在引理 3.1 证明。∎

**注 5.2（一致性）**：$o(1)$ 只依赖 $\omega$ 在 $v_0$ 附近的连续模、$W$ 的 $C^1$ 范数与 $\ell\to\infty$，对 $W\in\{v,w\}$ 及 $v_0\in\{u,u+1\}$ 一致（有限族）。原稿未声明此点，本文件补上。【补证】

---

## 6. 引理 (6)：矩阵行和 $\sum_a S_a$

本节把原稿 L186–L204 的两项分开算到底。两个**换序恒等式**是全部内容的来源：
\[
\text{(6.a)}\quad a-m=:h\ \Rightarrow\ \mathbf 1_{(a-m,Q)=1}=\mathbf 1_{(h,Q)=1};
\qquad
\text{(6.b)}\quad a+m=:t\ \Rightarrow\ \mathbf 1_{(a+m,Q)=1}=\mathbf 1_{(t,Q)=1}.
\]

**引理 6.1（原 (L202–204) / (6.4)）**：设 $b_a,S_a$ 如 (1.11)。则
\[
\sum_{a\in\mathbb Z}S_a
=\frac{MH}{\log z}\bigl\{\omega(u)-\omega(u+1)+o(1)\bigr\},
\tag{6.1}
\]
$o(1)$ 当 $z\to\infty$（$u$ 固定）。

**证明**：记 $T_1,T_2$ 分别为 $S_a$ 中第一、第二个示性函数对应的和（$S_a=T_{1,a}-T_{2,a}$，$\sum_aS_a=T_1-T_2$）。

### 6.1 第一项 $T_1$

对 $a$ 求和并用 (6.a) 换序 $h=m-a$（$a$ 跑遍 $\mathbb Z$，$h$ 跑遍 $\mathbb Z$）：
\[
T_1=\sum_{a}\sum_{m\ \mathrm{odd}}\Lambda(m)w\Bigl(\frac mM\Bigr)v\Bigl(\frac{m-a}{H}\Bigr)\mathbf 1_{(a-m,Q)=1}
=\Bigl(\sum_{m\ \mathrm{odd}}\Lambda(m)w\Bigl(\frac mM\Bigr)\Bigr)
\Bigl(\sum_{h\in\mathbb Z}\mathbf 1_{(h,Q)=1}v\Bigl(\frac hH\Bigr)\Bigr).
\tag{6.2}
\]
（$b_a$ 的支撑使 $h=m-a\in(H,2H)$，又 $v$ 支撑于 $(1,2)$，故 $h>0$。）

- **第一个因子**：$m=1$ 项为 $0$，$m=2$ 项 $w(2/M)=0$（因 $2/M<1$），故它就是全体整数上的光滑 PNT 和：
  \[
  \sum_{m\ge1}\Lambda(m)w\Bigl(\frac mM\Bigr)=M\Bigl(\int_0^\infty w+o(1)\Bigr)=M(1+o(1)),
  \tag{6.3}
  \]
  误差 $o(M)$ 来自 $\psi(t)=t+o(t)$ + 分部求和（$\int w=1$）。
- **第二个因子**：由引理 5.1 取 $c_0=1$、$v_0=u$、$W=v$、$Y=H$：
  \[
  \sum_{(h,Q)=1}v\Bigl(\frac hH\Bigr)=\frac{H}{\log z}\bigl(\omega(u)+o(1)\bigr).
  \tag{6.4}
  \]
  注意这里还要求 $h>0$：$v(h/H)\ne0\Rightarrow h\in(H,2H)>0$ ✓；且 $(h,Q)=1$ 自动使 $h$ 为奇数（$2\mid Q$），但引理 5.1 的求和是对**全部**整数 $n\ge1$ 的，故一致。

合并 (6.2)–(6.4)：
\[
T_1=\Bigl(\frac{MH}{\log z}\Bigr)\bigl(\omega(u)+o(1)\bigr).
\tag{6.5}
\]
误差账本：$M\cdot o(H/\log z)=o(MH/\log z)$；$o(M)\cdot H/\log z=o(MH/\log z)$。两项均可。

### 6.2 第二项 $T_2$

对 $a$ 求和并用 (6.b) 换序 $t=a+m$：
\[
T_2=\sum_{t\in\mathbb Z}\mathbf 1_{(t,Q)=1}\,\Psi(t),\qquad
\Psi(t):=\sum_{m\ \mathrm{odd}}\Lambda(m)w\Bigl(\frac mM\Bigr)v\Bigl(\frac{2m-t}{H}\Bigr).
\tag{6.6}
\]
**断言**：对 $t\in(2M,4M-H)$（这是 $w(t/2M)\ne0$ 且 $\Psi(t)$ 可能非零的主要区间），对**任意给定**的 $\eta>0$（即 Huxley (1.9) 中的那个 $\eta$；可取任意小），
\[
\Psi(t)=\frac H2\,w\Bigl(\frac t{2M}\Bigr)+O(\eta H)+o(H),\qquad \text{对 }t\text{ 一致}.
\tag{6.7}
\]
（之所以保留 $\eta$：下文要对 $O(M)$ 个 $t$ 求和，必须让每个 $t$ 的误差为 $o(H/\log z)$ 量级，见本小节末的取法。）
**证明（短区间 PNT + 分部求和）**：
$v((2m-t)/H)\ne0\Rightarrow s:=2m-t\in(H,2H)$，即 $m\in(\frac{t+H}{2},\frac{t+2H}{2})$，区间长 $H/2$。又 $2\mid Q$、$(t,Q)=1\Rightarrow t$ 奇；$m$ 奇 ⇒ $s$ 奇。令 $n=(t+s)/2$。当 $s$ 取遍 $(H,2H)$ 中的奇数时，$n$ 取遍一段长 $H/2$ 的连续整数区间 $(y,y+H/2]$，其中 $y=(t+H)/2$。于是
\[
\Psi(t)=\sum_{y<n\le y+H/2}\Lambda(n)\,w\Bigl(\frac nM\Bigr)v\Bigl(\frac{2n-t}{H}\Bigr).
\tag{6.8}
\]
令 $f(n)=w(n/M)v((2n-t)/H)$。因 $|w'|\le C$，在 $n\in(y,y+H/2]$（此时 $n\asymp M$）上，由 $n=(t+s)/2$、$s\in(H,2H)$ 得 $\bigl|\frac nM-\frac t{2M}\bigr|=\frac{s}{2M}\le\frac HM=\frac1z$，故
\[
f(n)=w\Bigl(\frac t{2M}\Bigr)v\Bigl(\frac{2n-t}{H}\Bigr)+O\Bigl(\frac HM\Bigr).
\tag{6.9}
\]
于是
\[
\Psi(t)=w\Bigl(\frac t{2M}\Bigr)\sum_{y<n\le y+H/2}\Lambda(n)v\Bigl(\frac{2n-t}{H}\Bigr)+O\Bigl(\frac HM\cdot H\log(2M)\Bigr).
\tag{6.10}
\]
最后一个 $O$ 用 $\sum_{n\in(y,y+H/2]}\Lambda(n)\ll H\log(2M)$；因 $H/M=1/z$，它 $=O(H\log M/z)=o(H)$。

对主项用**分部求和 + Huxley**。需要：对 $y\asymp M$、$0\le s\le H/2$，
\[
\psi(y+s)-\psi(y)=s+O(\eta s)+O\bigl(M^{7/12+\eta}\log M\bigr)\qquad\text{一致}.
\tag{6.11}
\]
证明 (6.11)：当 $s\in[M^{7/12+\eta},H/2]$ 时用 (1.9)（$x=y\asymp M$，$h=s\le H/2\le M^{1-\eta}$，$\eta<1/12$），得偏差 $\le\eta s\le\eta H/2$；当 $s<M^{7/12+\eta}$ 时用平凡界：增量 $\le\sum_{y<n\le y+s}\Lambda(n)\le s\log(y+s)\ll M^{7/12+\eta}\log M$；而 $H=M^{u/(u+1)}$（$u>4$）给出 $M^{7/12+\eta}\log M=o(H)$，因为 $(u+1)(7/12+\eta)<u$ 对 $u>4$、$\eta$ 小成立。故一致地 $|\Delta(s)|\le\eta H/2+o(H)$。

现在分部求和。写 $\psi_1(s)=\psi(y+s)=\psi(y)+s+\Delta(s)$，(6.11) 给出 $\sup_{0\le s\le H/2}|\Delta(s)|\le\eta H/2+o(H)$。由 $d\psi(y+s)=\Lambda(y+s)ds$ 的 Stieltjes 分部求和：
\[
\sum_{y<n\le y+H/2}\Lambda(n)v\Bigl(\frac{2n-t}{H}\Bigr)
=\int_0^{H/2}\tilde v(s)\,d\psi_1(s)
=\tilde v\Bigl(\frac H2\Bigr)\psi_1\Bigl(\frac H2\Bigr)-\tilde v(0)\psi_1(0)-\int_0^{H/2}\psi_1(s)\tilde v'(s)\,ds,
\]
其中 $\tilde v(s)=v((2(y+s)-t)/H)$，$\tilde v(0)=v(1)=0$，$|\tilde v'|\le 2\|v'\|_\infty/H$。把 $\psi_1=\psi(y)+s+\Delta$ 代入：$\psi(y)$ 的常数项恰好抵消（因为 $\tilde v(H/2)-\tilde v(0)-\int_0^{H/2}\tilde v'=0$），于是
\[
=\ \int_0^{H/2}\tilde v(s)\,ds\ +\ O\Bigl(\sup|\Delta|\,\bigl(1+\textstyle\int|\tilde v'|\bigr)\Bigr)
=\frac H2\cdot\int_1^2 v+\ O(\eta H)+o(H)=\frac H2+O(\eta H)+o(H),
\tag{6.12}
\]
其中 $\int_0^{H/2}v((2(y+s)-t)/H)ds=\frac H2\int_1^2v(u)du=\frac H2$，而 $\int|\tilde v'|\le\frac{2\|v'\|_\infty}{H}\cdot\frac H2=O(1)$。把 (6.12) 与 (6.10) 合并即得 (6.7)。∎

**边界项（原稿未提，hex-a P4）**：对 $t\in(4M-H,4M)$，$\Psi(t)=0$（因 $2m-t\le4M-t<H$），而公式 (6.7) 给 $O(H)$；这样的 $t$ 有 $O(H)$ 个，总贡献 $O(H^2)=o(MH/\log z)$（因 $H\log z/M=\log z/z\to0$）。$t\le2M-2H$ 时 $\Psi=0$ 且 $w(t/2M)=0$，无差。此外对 $t\in(2M-2H,2M)$，$w(t/2M)=0$（$t/2M<1$），而由 (6.9) 型展开 $\Psi(t)=O(H\log M/z)$（因该处 $m/M=1+O(H/M)$ 且 $w(1)=0,\ |w'|\le C$）；这样的 $t$ 有 $O(H)$ 个，总贡献 $O(H^2\log M/z)=o(MH/\log z)$。故 (6.6) 的求和可整体用 (6.7)。【补证】

现在对 $t$ 求和。$t$ 的范围有 $O(M)$ 个整数，所以取定 Huxley 的 $\eta$ 为
\[
\eta:=(\log z)^{-2}
\]
（(1.9) 对每个固定 $\eta>0$ 成立，故合法）。逐项误差的显式形式为
\[
\Psi(t)=\frac H2w\Bigl(\frac t{2M}\Bigr)+O\bigl(\eta H+M^{7/12+\eta}\log M\bigr)+O\bigl(H\log M/z\bigr),
\]
对 $O(M)$ 个 $t$ 求和：
\[
\sum_t\Bigl[O(\eta H)+O\bigl(M^{7/12+\eta}\log M\bigr)+O\bigl(H\log M/z\bigr)\Bigr]
=O\bigl(\eta MH\bigr)+O\bigl(M^{13/12+\eta}\log M\bigr)+O\bigl(MH\log M/z\bigr).
\]
取 $\eta=(\log z)^{-2}$ 时第一项 $=o(MH/\log z)$；其余两项分别因
$\frac{13}{12}+\eta<\frac{u}{u+1}$（$u>4$）与 $\frac{\log M\log z}{z}\to0$ 也为 $o(MH/\log z)$。
于是
\[
T_2=\sum_{t\in\mathbb Z}\mathbf 1_{(t,Q)=1}\frac H2w\Bigl(\frac t{2M}\Bigr)+o(MH/\log z)
=\frac H2\sum_{(t,Q)=1}w\Bigl(\frac t{2M}\Bigr)+o(MH/\log z),
\]
用引理 5.1 取 $c_0=2$、$v_0=u+1$、$W=w$、$Y=2M=2z^{u+1}$：
\[
\sum_{(t,Q)=1}w\Bigl(\frac t{2M}\Bigr)=\frac{2M}{\log z}\bigl(\omega(u+1)+o(1)\bigr).
\tag{6.13}
\]
于是
\[
T_2=\frac H2\cdot\frac{2M}{\log z}\bigl(\omega(u+1)+o(1)\bigr)
=\frac{MH}{\log z}\bigl(\omega(u+1)+o(1)\bigr).
\tag{6.14}
\]

### 6.3 合并

(6.5) 减 (6.14)：
\[
\sum_a S_a=T_1-T_2=\frac{MH}{\log z}\bigl\{\omega(u)-\omega(u+1)+o(1)\bigr\}.
\]
这就是 (6.1)。误差账本汇总：

| 来源 | 大小 | 相对 $MH/\log z$ |
|---|---|---|
| (6.3) 光滑 PNT | $o(M)$ | $o(1)$ |
| (6.4)(5.1) 的 $o(1)$ | $o(H/\log z)$ | $o(1)$ |
| (6.10) 第二项 $H/M$ 误差 | 每个 $t$：$O(H\log M/z)$；总计 $O(MH\log M/z)$ | $O(\log M\log z/z)$ |
| (6.12) 短区间误差 | $O(\eta H)+o(H)$ 每个 $t$，共 $O(M)$；取 $\eta=(\log z)^{-2}$ | $o(1)$ |
| $t\in(4M-H,4M)$ 边界（P4） | $O(H^2)$ | $O(H\log z/M)=O(\log z/z)$ |
| (6.13) 的 $o(1)$ | $o(M/\log z)$ | $o(1)$ |

全部为 $o(1)$（$z\to\infty$，$u$ 固定）。∎

**注 6.2（原稿的"$M\cdot\frac H{\log z}$"与"$\frac H2\cdot\frac{2M}{\log z}$"从哪来）**：这正是任务要求的解释——
$T_1$ 中**对 $a$ 求和给出因子 $M(1+o(1))$**（第一因子 (6.3)），而 $h=m-a$ 的 Buchstab 和给出 $\frac H{\log z}\omega(u)$；
$T_2$ 中**对 $a$ 求和改成对 $t=a+m$ 求和**，每个 $t$ 的内和主项是 $\frac H2w(t/(2M))$（长度 $H$ 的 $s$-区间中只有一半是奇数，故 $H/2$），再对 $t$ 用 Buchstab（尺度 $2M$，参数 $u+1$）给出 $\frac{2M}{\log z}\omega(u+1)$。两个"$M$"的来源不同：前者来自 $w(m/M)$ 的光滑 PNT，后者来自 $w(t/2M)$ 的 Buchstab 和。

---

## 7. 存在大的 $S_a$（鸽笼，原 L208–209）

**引理 7.1**：存在**偶数** $a$ 使
\[
S_a\ \ge\ \frac{c(u)}{3}\cdot\frac{H}{\log z}
\qquad (X\ \text{充分大}).
\tag{7.1}
\]
**证明**：
(a) **$a$ 的个数**：$b_a\not\equiv0$ 需要存在 $m$ 同时满足 $m\in(M,2M)$ 与 $m-a\in(H,2H)$，即 $a\in(M-2H,2M-H)$。故至多 $O(M)$ 个整数 $a$ 有效。
(b) **奇 $a$ 贡献为零**：设 $a$ 为奇数。$m$ 为奇数，故 $a\pm m$ 为偶数；又 $Q$ 为偶数（引理 3.1(ii)），故 $(a\pm m,Q)\ge2$，两个示性函数都是 $0$，$S_a=0$。
(c) **鸽笼**：由 (6.1)，当 $X$ 充分大时 $\sum_aS_a\ge\frac{MH}{2\log z}c(u)$。求和只涉及 (a) 中的 $O(M)$ 个 $a$，且奇 $a$ 为 $0$，故
\[
\max_{a\ \mathrm{even}}S_a\ \ge\ \frac{\sum_{a\ \mathrm{even}}S_a}{\#\{a\ \mathrm{even},\ b_a\not\equiv0\}}
\ \ge\ \frac{MHc(u)/(2\log z)}{M+1}.
\]
这里偶数 $a$ 的个数 $\le\frac{M+H}{2}+1\le M+1$（$H\le M$），故 $\frac{M}{M+1}\ge\frac23$，从而 $\max_{a\ \mathrm{even}}S_a\ge\frac{c(u)}{3}\cdot\frac H{\log z}$。∎

**注 7.2**：原稿一句"Only $O(M)$ values of $a$ occur, and odd $a$ contribute zero... Fix an even $a$ with $S_a\gg H/\log z$"——逻辑完整，只需把 (a)(b)(c) 三句写出来。**关键常数为 $c(u)$，它不依赖 $X$，但（见 §12）超级小。**【补证】

---

## 8. 从 $S_a$ 到 $B_N$ 的平均与计数

固定引理 7.1 的偶 $a$。令
\[
A=\{N\in[X,2X]:\ N\equiv a\ (\mathrm{mod}\ Q)\},\qquad K=|A|=\frac XQ+O(1).
\tag{8.1}
\]
（$N\equiv a\ (\mathrm{mod}\ Q)$、$a$ 偶、$Q$ 偶 ⇒ $N$ 偶；这正是定理要的偶数。）

### 8.1 单个模数的平均

**引理 8.1**：设 $a$ 偶且满足 (7.1)，$B_N(b_a)$ 如 (1.2)。则
\[
\frac1K\sum_{N\in A}B_N(b_a)
=\frac Q{\varphi(Q)}\,S_a+o(H)\ \gg\ H .
\tag{8.2}
\]
**证明**：分四步。

**(i) 打开 $\Lambda(N\pm m)$。** 对奇数 $m$（$m\le2M$），由 (4.1)（取 $y=2X-m$ 与 $y=X-m$，两者都在 $[X/2,3X]$）：
\[
\sum_{N\in A}\Lambda(N-m)
=\sum_{\substack{X-m\le n\le2X-m\\ n\equiv a-m\,(Q)}}\Lambda(n)
=\frac{X}{\varphi(Q)}\mathbf 1_{(a-m,Q)=1}+O\bigl(Xe^{-c_3\sqrt L}\bigr),
\tag{8.3}
\]
误差用 (4.7) 处理非单位类；$\Lambda(N+m)$ 同理（$N+m\in[X,3X]$，$y=2X+m,X+m\in[X/2,3X]$）。

**(ii) 去掉 $(m,N)>1$。** (1.2) 中的 $(m,N)=1$ 限制：若 $(m,N)>1$，设 $p\mid(m,N)$ 奇（$m$ 奇），则 $p\mid N-m$ 且 $p\mid N+m$，$\Lambda(N\pm m)\ne0$ 迫使 $N\pm m=p^{j_\pm}$。对固定 $N$，这样的 $m=p^j$（$p\mid N$、$p^j\le2M$）个数 $\le\sum_{p\mid N}\log(2M)/\log p\le\log(2M)\log N$，每项贡献 $\le(\log(2M))^2$。故
\[
\sum_{N\in A}\sum_{\substack{m\ \mathrm{odd}\\(m,N)>1}}\Lambda(m)b_a(m)\bigl(\Lambda(N-m)-\Lambda(N+m)\bigr)
\ \ll\ K\log^3(2M)\log(2X)=o(KH).
\tag{8.4}
\]
（推导：每个 $N$ 的贡献 $\le2\log(3X)\cdot\log(2M)\cdot(\#m)\le2\log(3X)\log(2M)\cdot\omega(N)\log(2M)/\log2\ll\log^3(2M)\log(2X)$，因为 $\omega(N)\le\log N/\log\log N\ll\log N$。$H=z^u\to\infty$ 故除以 $K$ 后 $=O(\log^4 L)=o(H)$。）

**(iii) 用 (8.3)。** 结合 (i)(ii)：
\[
\sum_{N\in A}B_N(b_a)
=\frac{X}{\varphi(Q)}S_a+O\Bigl(Xe^{-c_3\sqrt L}\sum_{m}\Lambda(m)b_a(m)\Bigr)+o(KH).
\]
这里 $\sum_m\Lambda(m)b_a(m)\ll H$：由 $b_a$ 的支撑，$m$ 落在一个长度 $H$ 的区间内且 $m\asymp M$，用 (6.11) 型短区间 PNT（分部求和，$H\gg M^{7/12}$）得 $\ll H$（或先用粗界 $H\log M$，对下面的结论也够——只需 $e^{-c_3\sqrt L}H\log M=o(H)$，显然）。于是
\[
\sum_{N\in A}B_N(b_a)=\frac{X}{\varphi(Q)}S_a+o(KH).
\tag{8.5}
\]
除以 $K=X/Q+O(1)$：$\frac{X}{K\varphi(Q)}=\frac Q{\varphi(Q)}(1+O(Q/X))$，且 $Q/X\to0$（$Q\le P=e^{z+o(z)}$），故得 (8.2)。最后用 (3.3) 与 (7.1)：
\[
\frac Q{\varphi(Q)}S_a\ \ge\ (1-o(1))e^\gamma\log z\cdot\frac{c(u)}{3}\frac H{\log z}
=\frac{e^\gamma c(u)}{4}H\ \gg\ H .
\]
∎

### 8.2 逐点上界与计数

**引理 8.2**：逐点
\[
|B_N(b_a)|\le 2\log(3X)\sum_m\Lambda(m)b_a(m)\ll H\log X .
\tag{8.6}
\]
**证明**：$|\Lambda(N-m)-\Lambda(N+m)|\le2\log(3X)$；$\sum_m\Lambda(m)b_a(m)$ 的估计同 8.1(iii)（$b_a\le1$，$m$ 在长度 $H$ 的区间内，$m\asymp M$，短区间 PNT 给 $\ll H$）。∎

**推论 8.3**：存在集合 $\mathcal A_1\subset A$，
\[
|\mathcal A_1|\ \gg\ \frac{c(u)}{\log X}\cdot K\ \gg\ \frac{c(u)\,X}{Q\log X},
\tag{8.7}
\]
使每个 $N\in\mathcal A_1$ 满足 $B_N(b_a)\ge \frac{e^\gamma c(u)}{8}H=:c_4H$。
**证明**：若 $\mathcal G=\{N\in A: B_N\ge c_4H\}$ 太小，则由 (8.2)（平均 $\ge 2c_4H$）与 (8.6)：$2c_4HK\le\sum_A B_N\le|\mathcal G|H\log X+(K-|\mathcal G|)c_4H$ ⇒ $c_4KH\le|\mathcal G|H\log X$ ⇒ $|\mathcal G|\ge c_4K/\log X$。∎

### 8.3 剔除素数幂邻域（原 L231–233）

**引理 8.4**：设
\[
\mathcal A_2=\{N\in\mathcal A_1:\ \forall\ \text{素数幂 }q=p^j\ (j\ge2),\ q\in[X/2,3X],\ |N-q|>2M\}.
\tag{8.8}
\]
则 $|\mathcal A_2|\gg c(u)X/(Q\log X)$ 且 $|\mathcal A_2|\ge Xe^{-L^\varepsilon}$（$X$ 充分大）。
**证明**：$[X/2,3X]$ 中的真素数幂（$j\ge2$）个数 $\ll\sqrt X+X^{1/3}\ll\sqrt X$；每个 $q$ 覆盖 $N\in[q-2M,q+2M]$，至多 $O(M)$ 个整数。故删去的 $N$ 的个数 $\ll M\sqrt X$。另一方面由 (8.7)，$|\mathcal A_1|\gg c(u)Xe^{-z}/(L)$（用 $Q\le e^{z+o(z)}$）。需要
\[
\frac{c(u)Xe^{-z}}{L}\gg M\sqrt X+Xe^{-L^\varepsilon},
\tag{8.9}
\]
即 $M\sqrt X=o(c(u)Xe^{-z}/L)$（$\sqrt X=e^{L/2}\ll X e^{-L^\varepsilon}$，$M=L^{O(1)}$）✓，以及
\[
\frac{c(u)e^{-z}}{L}\ \ge\ 2e^{-L^\varepsilon}.
\tag{8.10}
\]
(8.10) 是本文**唯一需要"非常大 $X$"的定量条件**，等价于
\[
L^\varepsilon\ \ge\ \log\frac1{c(u)}+z+\log L+O(1).
\tag{8.11}
\]
因 $z=L^{d}=o(L^\varepsilon)$（$d=\varepsilon/3<\varepsilon$），(8.11) 的实质内容是 $L^\varepsilon\ge\log(1/c(u))+O(\log L)$。由引理 7.1 的 $u$ 固定，$c(u)$ 固定，故 (8.11) 对充分大 $L$ 成立。∎

**注 8.5（$c(u)$ 进入阈值）**：(8.11) 已是第一个把 $c(u)$ 放进 $X$ 门限的条件，但它在 §12 的账本里远不是最强者。

---

## 9. 关键缺口：$A_+\ge0$（原 L234）

这是 hex-a 指出的**唯一实质缺口**，也是本文件最重要的补笔。

**定义（原 L234 的两项）**：对固定的 $N\in\mathcal A_2$，令
\[
A_-(N):=\sum_{\substack{m\ \mathrm{odd}\\(m,N)=1}}\Lambda(m)b_a(m)\Lambda(N-m),\qquad
A_+(N):=\sum_{\substack{m\ \mathrm{odd}\\(m,N)=1}}\Lambda(m)b_a(m)\Lambda(N+m).
\tag{9.1}
\]
则 $B_N(b_a)=A_-(N)-A_+(N)$。

**引理 9.1（补证）**：对 $N\in\mathcal A_2$，
\[
A_-(N)\ \ge\ B_N(b_a)\ \ge\ c_4H .
\tag{9.2}
\]
**证明**：$w,v\ge0$（§1.4 取非负），$b_a(m)=w(m/M)v((m-a)/H)\ge0$；$\Lambda\ge0$。故被求和项全部 $\ge0$，即
\[
A_+(N)\ \ge\ 0 .
\tag{9.3}
\]
于是
\[
A_-(N)=B_N(b_a)+A_+(N)\ \ge\ B_N(b_a)\ \ge\ c_4H .
\tag{9.4}
\]
∎

**注 9.2（为什么不能改成"$A_+$ 可忽略"）**：由 §6 的计算，$A_+$ 的平均主项是 $T_2$ 型 Buchstab 和，$\asymp\frac Q{\varphi(Q)}\cdot\frac{H}{\log z}\omega(u+1)\asymp H$，与 $A_-$ 同量级（差一因子 $\omega(u)/\omega(u+1)=1+O(c(u)/e^{-\gamma})$）。**"$A_+$ 小"是错的；正确的、也是唯一需要的，是"$A_+\ge0$"。** 这一点原稿没写，按字面读是缺口；补上 (9.3) 后完全严格。【补证】

---

## 10. 素数对计数与最后组装

### 10.1 至少 $(\log N)^D$ 个素数对（原 L235–237）

对 $N\in\mathcal A_2$，由 (9.2)：
\[
A_-(N)=\sum_{\substack{m\ \mathrm{odd}\\(m,N)=1}}\Lambda(m)b_a(m)\Lambda(N-m)\ \ge\ c_4H .
\tag{10.1}
\]
**(i) 去掉 $m$ 为真素数幂的项。** $m=p^j$、$j\ge2$、$m\le2M$ 的个数 $\ll\sqrt M\log M$，每项权重 $\le(\log2M)(\log3X)$，故这部分贡献
\[
\ll\sqrt M\log M\cdot\log(2M)\log(3X)=o(H)
\tag{10.2}
\]
（用 $H=z^u$、$\sqrt M=z^{(u+1)/2}$、$u>4$ ⇒ $\sqrt M\log^3L/H=z^{(1-u)/2}\log^3L\to0$）。
**(ii) 剩下的 $m$ 是素数。** 对 $m$ 素数，$\Lambda(m)=\log m>0$，$\Lambda(N-m)>0$；若 $N-m$ 是真素数幂 $q=p^j,j\ge2$，则 $|N-q|=m\le2M$ 与 $N\in\mathcal A_2$ 的 (8.8) 矛盾。故 $N-m$ 是素数。（$N-m\in[X-2M,2X-M]\subset[X/2,3X]$ ✓。）又 $m\asymp M<N/10$ ⇒ $m<N-m$，两个素数不同。
**(iii) 计数。** 由 (i)(ii)，素数对的总权重 $\ge c_4H-o(H)\ge\frac{c_4}{2}H$。每个素数对 $m<N$ 的贡献 $\Lambda(m)\Lambda(N-m)\le\log(2M)\log(3X)\le L^2$（$X$ 充分大，$M\le X$）。故素数对个数
\[
\ge\ \frac{c_4H}{2L^2}\ =\ \frac{c_4}{2}L^{du-2}
\ \ge\ L^{D}\ =\ (\log N)^D .
\tag{10.3}
\]
最后一个不等式：由 (2.4) 之 $d(\frac u2-1)>D+2$ 得 $du>2D+4+2d$，故 $du-2-D>D+2+2d$，从而
$$\frac{L^{du-2}}{L^D}=L^{du-2-D}\ \ge\ L^{D+2+2d}\ \ge\ \frac{2}{c_4}$$
对充分大 $L$ 成立（$c_4$ 固定；这一步只要求 $\log L\gg \log(1/c_4)/(D+2+2d)$，被 (12.4) 的门限蕴含）。【已证】
**(iv) 小素数上界**：$p=m\le2M=2z^{u+1}=2L^{d(u+1)}\le L^{d(u+1)+1}=(\log N)^{d(u+1)+1}$（$L\ge2$）。因此定理 1.1 结论 1 中的 $C$ 可取
\[
C=d(u+1)+1 .
\tag{10.4}
\]

### 10.2 算子范数下界与 $D=2$ 的 contradiction（原 L238–242）

**引理 10.1**：设 $N\in\mathcal A_2$ 且 GRH($N$) 成立。则
\[
\sqrt N\,\|T_N\|\ \gg\ \frac{H^{3/2}}M=z^{u/2-1}=(\log X)^{d(u/2-1)}>(\log N)^D .
\tag{10.5}
\]
**证明**：$b_a$ 的支撑含于 $[M,2M]$ 与 $(a+H,a+2H)$（长度 $H$）；且
\[
\|b_a\|_\infty\le\|w\|_\infty\|v\|_\infty,\quad
H\|b_a'\|_\infty\le \frac HM\|w'\|_\infty\|v\|_\infty+\|w\|_\infty\|v'\|_\infty\ll1 .
\]
（$H/M=1/z\to0$。）于是 $\|b_a\|_\infty+H\|b_a'\|_\infty\le C_0$ 对一切 $a,X$ 一致；**把 $b_a$ 换成 $b_a/C_0$ 即满足 (1.1)**，而这只是把下面的不等式两边同乘一个绝对常数（$B_N$ 对 $b$ 线性），不影响任何结论。由输入 A（(1.3)）与 (9.2)：
\[
\|T_N\|\ \gg\ \frac{|B_N(b_a)|}{M\sqrt{N/H}}\ \gg\ \frac{c_4H\sqrt H}{M\sqrt N},
\]
即 $\sqrt N\|T_N\|\gg c_4H^{3/2}/M=c_4z^{u/2-1}=c_4(\log X)^{d(u/2-1)}$。由 (2.4) 的 $d(\frac u2-1)>D+2$，得
$(\log X)^{d(u/2-1)}>(\log X)^{D+2}\ge \frac2{c_4}(\log X)^D$（$X$ 充分大），故 $c_4(\log X)^{d(u/2-1)}>(\log N)^D$（用 $\log N=(1+o(1))\log X$）。∎

**推论 10.2（$D=2$ 反 (1.4)）**：取 $D=2$。由 (10.5)，$\sqrt N\|T_N\|>(\log N)^2$。另一方面 (1.4) 给出
\[
\sqrt N\|T_N\|\le(\log N)^{3/2}\sqrt{S(N)} .
\]
而
\[
S(N)=2\prod_{p>2}\Bigl(1-\frac1{(p-1)^2}\Bigr)\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}
\ \ll\ \prod_{\substack{p\mid N\\p>2}}\Bigl(1+\frac1{p-2}\Bigr)\ \ll\ \log\log N .
\tag{10.6}
\]
（(10.6) 的证明：$p\mid N$ ⇒ 或者 $p\le\log N$，此时 $\prod_{p\le\log N}(1+1/(p-2))\ll\log\log N$（Mertens）；或者 $p>\log N$，这样的素因子个数 $\le\frac{\log N}{\log\log N}$ 且每个因子 $\le1+\frac1{\log N}$，贡献 $\le e^{O(1/\log\log N)}$。）于是
\[
\sqrt N\|T_N\|\le(\log N)^{3/2}(\log\log N)^{1/2}<(\log N)^2
\]
对充分大 $N$ 成立，与 (10.5) 矛盾。故在 Dirichlet GRH 下 $\mathbf R$ 失败。∎

---

## 11. 重写后的定理与诚实清单

### 11.1 定理（本文件的严格版本，无有效性声明）

**定理 11.1**：设 $D>0$、$0<\varepsilon<1$。取 $u$ 如推论 2.3（存在，且只依赖 $D,\varepsilon$），$d=\varepsilon/3$，$C=d(u+1)+1$。令 $c_4>0$ 为 §8–§9 中出现的常数（依赖 $u$ 与绝对常数）。则存在 $X_0=X_0(D,\varepsilon,u)$，使得对一切 $X\ge X_0$，下面的集合
\[
\mathcal N:=\mathcal N(X)\subset[X,2X]\cap2\mathbb Z,\qquad |\mathcal N|\ge Xe^{-(\log X)^\varepsilon}
\tag{11.1}
\]
满足：对每个 $N\in\mathcal N$，
1. $N$ 至少有 $(\log N)^D$ 个不同的表示 $N=p+q$（$p<q$ 素数）且 $p\le(\log N)^C$；
2. 若 GRH($N$) 成立，则 $\sqrt N\|T_N\|>(\log N)^D$。

**证明**：由 §2 选 $u$，§3 构造 $Q$，§4–§6 得 (6.1)，§7 得偶 $a$，§8 得 $\mathcal A_2$ 且 $|\mathcal A_2|\ge Xe^{-L^\varepsilon}$（引理 8.4），§9 补 $A_+\ge0$，§10 得结论 1、2，且 $N$ 偶。取 $\mathcal N=\mathcal A_2$。∎

**注 11.2（非有效性）**：$u$ 由引理 2.2 的非构造性论证给出；$c(u)$ 没有正下界估计；故 $X_0(D,\varepsilon)$ 与式中的隐含常数**不可计算**。定理作为"存在"陈述成立；作为"可核验的定量结果"不成立。§12 说明即使按最乐观的 $c(u)$ 量级估计，$X_0$ 也是双重指数大。

### 11.2 与原稿的差异清单

| 原稿 | 本文件 | 性质 |
|---|---|---|
| L234 "the sum with $\Lambda(N-m)$ alone has weight $\gg H$" 无理由 | §9：$A_+\ge0$ ⇒ $A_-\ge B_N$ | 补证（唯一实质缺口） |
| L178–181 "Such $u$ occur arbitrarily far out" 一句 | 引理 2.2 完整证明（单调+反向传播） | 补证 |
| L186–204 两项各一行 | §6 完整：换序恒等式、短区间 PNT、分部求和、边界项 | 补证 |
| L208–209 鸽笼一句 | 引理 7.1 (a)(b)(c) | 补证 |
| L163 "Mertens 给乘积估计" | 引理 3.1 (3.3) 含 $\ell$ 修正 | 补证 |
| L171–172 "$t\ge z^2$" 边界情形 | 引理 5.1(b) 两段估计 | 补证 |
| L202 边界 $t\in(4M-H,4M)$ 未提（hex-a P4） | §6.2 边界项 $O(H^2)=o(MH/\log z)$ | 补证 |
| L73 $\Phi_f=uf(u)$ 笔误 | **不属于本文件范围**（rw-a 修正为 $\Phi_f=\sqrt u f(u)$） | 第一部分 |
| "充分大 $X$" 未讨论 | §12 定量：双重指数 | 补证/警示 |
| [3][6][7] 引言引用 | §1.3 明确装饰性 | 声明 |
| "(4) 的 $O(Xe^{-c\sqrt L})$" | 引理 4.1 完整（principal/imprimitive/(7.2)/$\sum_{r\mid Q}\varphi(r)=Q$） | 补证 |

### 11.3 补不出/未补的步骤（明确标注）

1. **$c(u)>0$ 在显式 $u$ 处的验证**：已知只有 $|\omega(u)-e^{-\gamma}|\ll u^{-u/2}$（上界），**没有**任何显式 $u$（要满足 (2.4)）处 $c(u)$ 的正下界。【未补，非有效】
2. **$u$ 的有效定位**：引理 2.2 是非构造的（只证不最终单调）。【未补，非有效】
3. **[T1] FKGMT Cor. 6 与 (7.2) 的证明**：引用；原文已由 hex-a 逐字核对。【引用·已核】
4. **[T2] Fan (1.3) 与 [T3] Huxley (1.9) 的证明**：引用。【引用·已核】
5. **输入 A（Lemma 2.1、(2)、(3)）的证明**：本文件不重复，见 rw-a。/ 输入 B (1.4)：Li–Liu。【引用·已核】
6. **常数 $c_4$ 的显式数值**：依赖 $u$ 与 [T1]–[T3] 的隐含常数，本文件未追踪。【未做，不影响定理真值】
7. **$\varepsilon$ 与 $D$ 同时任意时的统一 $X_0$**：不存在统一门限，$X_0$ 依赖两者。【说明】

---

## 12. 阈值分析：$c(u)$ 的估计与双重指数

### 12.1 文献上界（严格）

[T2] Fan 引述的 Tenenbaum Cor. III.6.5：
\[
\omega(u)=e^{-\gamma}+O(u^{-u/2})\qquad(u\to\infty).
\tag{12.1}
\]
于是（注意 $u+1\ge u$）
\[
|c(u)|=\bigl|\omega(u)-\omega(u+1)\bigr|\ \le\ 2C\,u^{-u/2}=2C\,e^{-\frac u2\log u}.
\tag{12.2}
\]
(12.2) 说明 $c(u)$ **超指数地小**。它是**上界**：恰好因此它给出 $1/c(u)$ 的**下界**，从而在 §12.3 给出阈值 $X_0$ 的**下界**（即"充分大"至少有多大）。但它给不出 $c(u)$ 的**正下界**，所以给不出 $X_0$ 的上界——"充分大"的确切位置仍是【非有效】的。§6–§8 的所有 $o(1)$ 都必须小于 $c(u)$（见 §6.3 与注 8.5 及 §10.1 中 (10.3) 前的讨论），这正是"充分大 $X$"的真正来源。

### 12.2 我们的数值（自算）

方法：按 (2.1) 逐区间做 Chebyshev 插值（60 次/单位区间，mpmath 140 位）；相邻区间的积分用 Chebyshev 原函数精确给出，无求积误差。校验：$\omega(3)-(1+\log2)/3<10^{-50}$；ODE 残差 $\max|u\omega'+\omega-\omega(u-1)|<3\times10^{-46}$；端点跳跃 $<5\times10^{-32}$。$u\ge29$ 后达到插值截断地板 $\sim5\times10^{-52}$，故数据只用到 $u\le28$。脚本：`r/rw/b/omega.py`。

| $u$ | $\omega(u)-e^{-\gamma}$ | $c(u)=\omega(u)-\omega(u+1)$ |
|---:|---:|---:|
| 2 | $-6.1459\cdot10^{-2}$ | $-6.4382\cdot10^{-2}$ |
| 3 | $+2.9229\cdot10^{-3}$ | $+2.9242\cdot10^{-3}$ |
| 4 | $-1.2422\cdot10^{-6}$ | $+3.7731\cdot10^{-6}$ |
| 5 | $-5.0153\cdot10^{-6}$ | $-5.2165\cdot10^{-6}$ |
| 6 | $+2.0123\cdot10^{-7}$ | $+2.0411\cdot10^{-7}$ |
| 7 | $-2.8774\cdot10^{-9}$ | $-2.8449\cdot10^{-9}$ |
| 8 | $-3.2477\cdot10^{-11}$ | $-3.4693\cdot10^{-11}$ |
| 9 | $+2.2166\cdot10^{-12}$ | $+2.2608\cdot10^{-12}$ |
| 10 | $-4.4175\cdot10^{-14}$ | $-4.4559\cdot10^{-14}$ |
| 11 | $+3.8444\cdot10^{-16}$ | $+3.8233\cdot10^{-16}$ |
| 12 | $+2.1073\cdot10^{-18}$ | $+2.2222\cdot10^{-18}$ |
| 14 | $+1.7461\cdot10^{-21}$ | $+1.7599\cdot10^{-21}$ |
| 16 | $+1.4456\cdot10^{-26}$ | $+1.3252\cdot10^{-26}$ |
| 18 | $-1.8297\cdot10^{-29}$ | $-1.8447\cdot10^{-29}$ |
| 20 | $-6.1503\cdot10^{-34}$ | $-6.1308\cdot10^{-34}$ |
| 22 | $+5.7080\cdot10^{-38}$ | $+5.7609\cdot10^{-38}$ |
| 24 | $+2.9458\cdot10^{-42}$ | $+2.9534\cdot10^{-42}$ |
| 26 | $-3.9188\cdot10^{-47}$ | $-3.9819\cdot10^{-47}$ |
| 28 | $-3.9149\cdot10^{-51}$ | $-4.4236\cdot10^{-51}$ |

**观察**：$c(u)$ 的符号约每步翻转；在 $u\le28$ 的完整输出（脚本 `r/rw/b/omega.py`，本文只摘录部分行）中，$c(u)>0$ 出现在 $u=4,6,9,11,12,14,16,17,19,22,24,27$ —— 引理 2.2 的存在性在数值上成立，且"正号 $u$"相当密集。

**拟合**（$u=12,\dots,28$，最小二乘）：
\[
\log|c(u)|\ \approx\ -1.2054\,u\log u-4.044,
\qquad\text{即}\quad
|c(u)|\approx e^{-1.205\,u\log u-4.04}.
\tag{12.3}
\]
与 (12.2) 比较：真实衰减 $e^{-1.205u\log u}$ 比已知上界 $e^{-0.5u\log u}$ **快** $e^{-0.7u\log u}$ 倍（在 $u\le28$ 范围内）。所以 (12.2) 是有效但很松的界。

### 12.3 阈值的定量

§6.3 的 $o(1)$ 中含 $C_u/\log z$（$C_u$ 为固定常数，含 $u$ 与 $[T1]$–$[T3]$ 的绝对常数）。要让 (6.1) 的**主项为正**并且 (7.1) 有正下界，必须
\[
\frac{C_u}{\log z}\ <\ \frac{c(u)}{2}
\qquad\Longleftrightarrow\qquad
\log z\ >\ \frac{2C_u}{c(u)}
\tag{12.4}
\]
（这一步是原稿"$o(1)$ 一致小于 $c(u)$"的定量含义）。其次 (8.11) 要求 $L^\varepsilon\ge\log(1/c(u))+z+O(\log L)$；由于
\[
\log X=L=z^{1/d}=\exp\Bigl(\frac1d\log z\Bigr)\ \ge\ \exp\Bigl(\frac{2C_u}{d\,c(u)}\Bigr),
\tag{12.5}
\]
(8.11) 自动满足（$L^\varepsilon=z^{\varepsilon/d}=z^3$ 远大于 $\log(1/c(u))$）。故**阈值由 (12.4) 支配**：
\[
\log\log X\ \ge\ \frac{2C_u}{d\,c(u)}=\frac{6C_u}{\varepsilon\,c(u)} .
\tag{12.6}
\]

**严谨下界**：把 (12.2)（即 $|c(u)|\le A u^{-u/2}$，$A=2C$）用于 (12.6)。因 $c(u)=|c(u)|>0$，故 $1/c(u)\ge u^{u/2}/A$，于是
\[
\log\log X\ \ge\ \frac{2C_u}{d\,c(u)}\ \ge\ \frac{2C_u}{dA}\,u^{u/2}\ \ge\ \frac{2C_u}{dA}\,u_0^{u/2},
\qquad u_0:=2+\frac{2(D+2)}{d}=2+\frac{6(D+2)}{\varepsilon}.
\tag{12.7}
\]
这是**严格**下界（modulo 未追踪的固定常数 $C_u,A$）。特别地，取 $u=u_0$：
\[
\log\log X\ \ge\ \frac{2C_u}{dA}\exp\Bigl(\frac{u_0}{2}\log u_0\Bigr)
=\exp\Bigl(\Theta_{D,\varepsilon}\Bigl(\frac{D+2}{\varepsilon}\log\frac{D+2}{\varepsilon}\Bigr)\Bigr),
\tag{12.7'}
\]
即"充分大 $X$"**至少**是双指数：$X\ge\exp(\exp(\exp(\Theta((D+2)\varepsilon^{-1}\log\varepsilon^{-1}))))$ 的量级。这正是 hex-a 所说"双重指数阈值"的**严格化版本**——**不需要任何关于 $c(u)$ 的猜测**，只需已知的上界 (12.2)。

**数值外推（非证明）**：若 $|c(u)|$ 处于 (12.3) 拟合值附近（$\approx e^{-1.205u\log u}$，远小于上界 $e^{-0.5u\log u}$），则 (12.6) 给
\[
\log\log X\ \gtrsim\ \frac{6C_u}{\varepsilon}\,e^{1.205\,u_0\log u_0},
\tag{12.8}
\]
比 (12.7) 大 $e^{0.7u_0\log u_0}$ 倍。据此可算具体量级（取 $C_u=1$）：

| $(D,\varepsilon)$ | $u_0$ | (12.7) 严谨：$\log\log X\gtrsim$ | (12.8) 若 $c$ 处于拟合值：$\log\log X\gtrsim$ |
|---|---:|---:|---:|
| $(2,\ 1/2)$ | 50 | $u_0^{u_0/2}=3.0\cdot10^{42}$ | $1.7\cdot10^{105}$ |
| $(2,\ 1/5)$ | 122 | $1.9\cdot10^{127}$ | $1.1\cdot10^{310}$ |
| $(2,\ 1/10)$ | 242 | $2.8\cdot10^{288}$ | $8.1\cdot10^{698}$ |

（表中 $u_0^{u_0/2}$ 取 $u^{u/2}$ 的精确幂次、忽略 $2C_u/(dA)$ 常数；第 4 列由 (12.3) 外推、只作量级参考。$u_0$ 取 (2.4) 的下界；若取更大的 $u$，两列都更大。）

### 12.4 对定理实际内容的影响（结论）

1. **定理真值不受影响**：【引用·已核】+【补证】给出的是"存在 $C(D,\varepsilon)$ 与 $X_0(D,\varepsilon)$"的真陈述（假设输入 A、B）。
2. **定理内容几乎为空**：对任何现实范围内的 $N$（乃至任何可想象的 $N$），(12.7) 的门限都不可达。因此该结果只能作为"$\mathbf R$ 对所有充分大 $N$ 失败"的**渐近**证据，不能作为"在 $X$ 量级内找到反例"的证据。它与我们组的数值（$\|T_N\|\approx0.22\log N$、$N\le300$）不矛盾，也不提供任何有限 $N$ 的信息。
3. **把 hex-a 的"双重指数"拆成两层**：hex-a 说"所有 $o(1)$ 必须小于这个天文数字 ⇒ 双重指数"。(i) 阈值的**下界**是严格的（(12.7)：只用已知上界 (12.2)，得 $\log\log X\ge c\,u_0^{u_0/2}$），所以"至少双指数"是【已证】；(ii) 阈值的**精确位置**不可知：$c(u)$ 缺正下界，$X_0$ 没有可计算上界，"(12.8) 的 $10^{105}$"只是按拟合值的量级参考。若 $c(u)$ 在所需 $u$ 处比 $e^{-1.2u\log u}$ 更小，门限还要更大——方向上只会更糟。
4. **一个正面推论**：若把 $u$ 替换为**任何显式**满足 (2.4) 与 $\omega(u)>\omega(u+1)$ 的整数（如 §12.2 表中的 $u=24$；对 $D=1,\varepsilon=9/10$ 有 $u_0=22$，故 $u=24$ 满足 (2.4)），则整个证明**变成可有效计算**的（阈值仍是 $e^{e^{10^{42}}}$ 量级，见上表同法）。这里 $c(24)\approx3\cdot10^{-42}$ 远大于我们的计算误差 $10^{-50}$，故正性在数值上可靠；严格化可用区间算术/有理算术把 $c(24)>0$ 做成证书。故"非有效"只来自 $u$ 的定位，不来自其他任何一步。【已证（正性为数值，可证书化）】

---

## 附录 A：$\omega$ 的数值方法（可复现）

脚本 `r/rw/b/omega.py`（Python + mpmath）。算法：
1. 区间 $[1,2]$：$\omega(u)=1/u$，用 $N=60$ 次 Chebyshev 插值表示。
2. 归纳：设 $[1,n]$ 上 $\omega$ 已知（逐单位区间 Chebyshev 表示 + 累积积分 $S_n=\int_1^n\omega$）。对 $u=n+\frac{1+x}{2}\in[n,n+1]$（$x\in[-1,1]$ 为 Chebyshev 节点），由 (2.2)：
   \[
   \omega(u)=\frac{1+S_{n-1}+\frac12 F_{n-1}(x)}{u},
   \]
   其中 $F_{n-1}$ 是 $[n-1,n]$ 上插值多项式的原函数（Chebyshev 积分公式精确给出）；再对 $[n,n+1]$ 做 Chebyshev 拟合。
3. 校验：$\omega(2)=1/2$（精确）；$\omega(3)=(1+\log2)/3$（误差 $<10^{-50}$）；微分方程残差 $<3\cdot10^{-46}$；单位端点跳跃 $<5\cdot10^{-32}$。截断地板 $\sim5\cdot10^{-52}$（$u\ge29$ 后数据不可用）。
4. 全表输出见 `r/rw/b/omega.py` 运行结果（本文 §12.2 节选）。

---

## 附录 B：引用条目（完整出处）

1. **K. Fan**, *Numerically explicit estimates for the distribution of rough numbers*, J. Number Theory **260** (2024), 120–150. DOI 10.1016/j.jnt.2024.01.008。用：(1.3)（=本文件 (1.8)），p.122；$\omega$ 性质引 Tenenbaum Cor. III.6.5。
2. **K. Ford, B. Green, S. Konyagin, J. Maynard, T. Tao**, *Long gaps between primes*, J. Amer. Math. Soc. **31** (2018), 65–105. arXiv:1412.5029v3。用：Cor. 6（B_Q ∈ {1}∪素数，B_Q ≫ log₂Q）、(7.2)（p.32–33）。条件见 §1.2 [T1]。
3. **M. N. Huxley**, *On the difference between consecutive primes*, Invent. Math. **15** (1971/72), 164–170. DOI 10.1007/BF01418933。用：$h\ge x^{7/12+\varepsilon}\Rightarrow\psi(x+h)-\psi(x)\sim h$（=本文件 (1.9)）。
4. **J. Li, J. Liu**, *A conditional proof of the Goldbach conjecture*, preprint, 2026（本地 `liu-goldbach.txt`）。用：Thm 6.1 与 $\delta_N$（=本文件 (1.4)）；以及输入 A 的算子框架。
5. **H. Maier**, *Primes in short intervals*, Michigan Math. J. **32** (1985), 221–225。——**装饰性引用，未使用**。
6. **A. Granville, K. Soundararajan**, *An uncertainty principle for arithmetic sequences*, Ann. of Math. (2) **165** (2007), 593–635。——**装饰性引用，未使用**。
7. **M. Pandey, K. Woo**, *Small-scale distribution of linear patterns of primes*, J. Lond. Math. Soc. (2) **110** (2024), e13001。——**装饰性引用，未使用**。
8. **G. Tenenbaum**, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., GSM 163, AMS, 2015. Thm III.6.4（Buchstab 渐近，Fan (1.8) 的来源）、Cor. III.6.5（$\omega(u)=e^{-\gamma}+O(u^{-u/2})$）。

---

## 附录 C：本任务的"自检问答"（给未读原文的复核者）

- **问：(4) 的误差是 $O(Xe^{-c\sqrt L})$ 还是 $O(\sqrt Xe^{-c\sqrt L})$？** 答：$X$。hex-a 用 PDF 页面图像核对过（pdftotext 的 $\sqrt{}$ 是排版伪影）。本文件 (4.1) 与之一致，且 (8.3) 的差分为 $X/\varphi(Q)$ 也需要 $X$ 型误差。
- **问：为什么 $Q$ 必须是偶数？** 答：为了 §7(b) 奇 $a$ 零贡献，从而鸽笼只能选到偶 $a$，而 $N\equiv a\pmod Q$ 自动为偶数（定理要求偶 $N$）。$\ell$ 为奇素数（$B\gg\log_2Q\to\infty$）保证 $2\mid Q$。
- **问：为什么 $\ell$ 必须 $\to\infty$？** 答：§5(b) 的 $Y/(\ell\log z)=o(Y/\log z)$ 需要；$\ell\gg\log\log X\to\infty$ 正好够。
- **问：$(m,N)=1$ 的限制和 $p\mid N$ 的项怎么处理？** 答：§8.1(ii)：每个 $N$ 只损失 $O(\log^3 L)$，被 $H\to\infty$ 吞掉（原稿 L220–221 的"Each costs $O(\log X)$ in total"）。
- **问：最后为什么不矛盾于我们组的数值（$\|T_N\|\approx0.22\log N$）？** 答：Hexagon 的结论 $\sqrt N\|T_N\|>(\log N)^D$ 即 $\|T_N\|>(\log N)^D/\sqrt N\to0$，比我们的数值弱得多；它只反 $(R)$ 的**上界** $\sqrt N\|T_N\|\le(\log N)^{3/2}\sqrt{S(N)}$，不反 $(S)$（$(S)$ 需要 $\|T_N\|\ge c_0$）。
