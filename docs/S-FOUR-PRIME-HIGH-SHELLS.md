# 高阶二进平移与长变量的除数相关

沿用[稀疏圆法估计](S-FOUR-PRIME-SPARSE.md)中的第二个 bump、$N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$|v|\le R=\lfloor N^{21/100}\rfloor$、符号 $s=\pm1$ 和圆法余项 $H=H_{s,v}$。这一节在 Dirichlet GRH 下把各二进层级的圆法余项替换为两个中心化 von Mangoldt 因子的卷积。展开两个长变量后，有效合并周期较短的除数对在每个高阶层级内都有任意幂节省。

## 在所有二进层级上替换余项

设 $Z=\lfloor N^{1/8}\rfloor$，$c_q$ 为 Ramanujan 和，取

$$
\mathcal L_Z(k)=(1-(-1)^k)
  \sum_{\substack{q\le Z\\ q\text{ 奇}}}\frac{\mu(q)c_q(k)}{\varphi(q)},\qquad
V_Z(k)=\Lambda(k)-\mathcal L_Z(k).
$$

记 $\mathcal Q_Z$ 为上述奇分母与其两倍的并集，$\mathfrak S_Z(n)=\sum_{q\in\mathcal Q_Z}\mu(q)^2c_q(n)/\varphi(q)^2$。由 $c_{2q}(k)=(-1)^kc_q(k)$，$\mathcal L_Z$ 就是对 $\mathcal Q_Z$ 的有限 Ramanujan 展开。令

$$
J_v=\int f(x)e(vx)\,dx,\qquad
B(n)=\frac1{N\mathfrak S(N)}
  \sum_{m\ {\rm odd}} f(m/N)e(vm/N)V_Z(m)V_Z(n+sm).
$$

对偶数 $n$ 且 $n/X$ 在 $\psi$ 的支撑上，有一致的逐点估计

$$
\frac{\widehat F_{s,v}(n)}{N\mathfrak S(N)}
  -\frac{\mathfrak S(n)J_v}{\mathfrak S(N)}
=B(n)+O_{f,\varepsilon}(N^{-1/8+\varepsilon}).
\tag{1}
$$

这里 $\psi\in C_c^\infty((1/3,3))$ 是稀疏笔记的固定光滑窗，因而在本范围有 $W((n+sm)/X)=1$。去掉偶数 $m$ 的误差为 $O_f(N^{-1}\log^3(2N))$，因为 $n$ 为偶数时两个变量同为偶数，且 $\mathcal L_Z$ 在偶数上为零。下面核对三项展开。

- 一项是原 $\Lambda(m)$ 乘 $\mathcal L_Z(n+sm)$。在模 $q$ 的单位群上，先对既约分子作 Parseval，归一化后误差为 $O_f(Z\sqrt{(1+|v|)/N}(\log(2N))^C)$。主项是 $J_v\mathfrak S_Z(n)$，因为显式公式的主系数为 $\mu(q)/\varphi(q)$。
- 另一项是 $\mathcal L_Z(m)$ 乘 $\Lambda(n+sm)$。同样在既约分子上作 Parseval。下方的平移窗显式公式给出归一化误差 $O_f(Z\sqrt{(K+|v|)/N}(\log(2N))^C)$。将长变量换回 $x=n+sm$ 后，主项也是 $J_v\mathfrak S_Z(n)$。
- 两个 $\mathcal L_Z$ 相乘时，$m$ 的有理频率相消当且仅当两个既约分母相等且分子匹配，主项仍为 $J_v\mathfrak S_Z(n)$。其余频率离整数至少 $(2Z)^{-2}$。因 $N/(2Z)^2\gg R$，对 $m$ 作 Poisson 求和后，剩余为任意幂小。

展开 $V_Z(m)V_Z(n+sm)$ 时，前两项被减去，第三项被加回。奇异级数的绝对截尾界给出 $|\mathfrak S(n)-\mathfrak S_Z(n)|\ll_\varepsilon Z^{-1}N^\varepsilon$，见[稠密圆法估计](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)。这些界给出 (1)。

### 带调制的平移窗显式公式

在 $n\asymp X$，将长度 $N$ 的窗口放在 $n$ 附近。对模 $q\le2Z$ 的字符，扣除主字符的积分项后，

$$
\left|\sum_x\Lambda(x)\chi(x)f\!\left(\frac{s(x-n)}N\right)e\!\left(\frac{vs(x-n)}N\right)
 - \mathbf 1_{\chi=\chi_0}NJ_v\right|
\ll_f \sqrt{N(K+|v|)}(\log(2N))^C .
\tag{2}
$$

在显式公式中写 $\kappa=n/N\asymp K$，用 $x=n\exp(z/\kappa)$。对零点 $1/2+i\gamma$，Mellin 变换等于

$$
\frac{n^{1/2+i\gamma}}{\kappa}
U\!\left(\frac\gamma\kappa+2\pi sv\right),\qquad
U(t)=\int b(z)
 e\!\left(vs[\kappa(e^{z/\kappa}-1)-z]\right)e^{itz}\,dz,
$$

其中 $b(z)=e^{z/(2\kappa)}f(s\kappa(e^{z/\kappa}-1))$ 的支撑与光滑范数均一致有界。记 $T=1+|v|/\kappa$。积分中的非线性相位的一阶及更高阶导数为 $O(T)$。用 Plancherel 和权 $(1+t^2/T^2)^{-1}$ 的 Cauchy–Schwarz，得 $\|U\|_1+\|U'\|_1\ll_f \sqrt T$。例如求 $U'$ 只需要把振幅换成 $izb(z)$，其空间 $L^2$ 范数为 $O_f(1)$，空间一阶导数的 $L^2$ 范数为 $O_f(T)$。

在 $|\gamma|\le N^4$ 内，每个单位区间的零点数为 $O(\log(2N))$。把 $U$ 的局部上确界按大小 $1/\kappa$ 的区间求和，界为 $\kappa\|U\|_1+\|U'\|_1$。在 $|\gamma|>N^4$ 时两次分部积分，利用 $|U(t)|\ll_f T^2/|t|^2$，这部分零点和为 $O_f(N^{-2})$。显式公式中零点总和遂为 $O_f(\sqrt n\sqrt{1+|v|/\kappa}(\log(2N))^C)$。主项、平凡零点与降导子去除的素数幂按通常的紧支撑显式公式处理。这给出 (2)。在既约分子上用它时，Gauss 和的平方总和为 $\varphi(q)^2$，所以分子平均的均方误差沿用 (2) 的平方。

### 从逐点估计到同余类能量

令 $M_a=15015\cdot2^a$，$1\le a\le j+1$，对系数列 $G$ 写

$$
T_a(G)=\frac{M_a}{N}\sum_{M_a\mid n}\psi(n/X)|G(n)|^2 .
$$

内层主弧的稀疏误差界同时适用于这些加权平方和。在固定弧偏移上，把 $M_a a'/q\bmod1$ 作为合并后的频率，其中 $a'$ 是既约分子。频率重合的证明只用到 $M_a$ 的奇部固定，并给出相同的重合界。大筛现在在长度 $O(X/M_a)$ 的移位窗口上使用，乘上 $M_a/N$ 后的常数至多为 $O(K+P^2)$，与原来的上界相同。宽弧主项延伸、奇异级数尾项也一致，因为 $(M_a/N)\sum_{M_a\mid n}\psi(n/X)\ll K$。

因此把 (1) 与稀疏笔记的三个内层弧误差界合并，得到

$$
T_a(\widehat H-B)\ll_{f,\psi,\varepsilon}N^{-1/20+\varepsilon}
\qquad(1\le a\le j+1).
\tag{3}
$$

其中逐点替换误差贡献 $O(KN^{-1/4+\varepsilon})$，圆法部分为 $O(N^{-3/50+\varepsilon})$。特别地，$\sqrt{T_a(\widehat H)}$ 与 $\sqrt{T_a(B)}$ 相差 $O_{f,\psi,\varepsilon}(N^{-1/40+\varepsilon})$。对充分大的 $N$ 取 $a_0=\lfloor(\log_2 N)/40\rfloor$，已有 $T_{a_0}(\widehat H)\ll N^{-1/40}(\log(2N))^C$，故 $T_{a_0}(B)$ 也有幂节省。于是高阶带符号总和 $T_{j+1}(\widehat H)-T_{a_0}(\widehat H)$ 为 $o(1/\log N)$，等价于

$$
T_{j+1}(B)-T_{a_0}(B)=o(1/\log N).
\tag{4}
$$

等价性用两个平方根的比较，因此无需预先假设这些能量有统一上界。

## 高阶层级里可去掉的除数对

对奇数 $y$，由 $\Lambda(y)=-\sum_{d\mid y}\mu(d)\log d$ 及 Ramanujan 和的除数展开，有 $V_Z(y)=\sum_{d\mid y}\nu_Z(d)$，其中

$$
\nu_Z(d)=-\mu(d)\log d
-2d\sum_{\substack{q\le Z\\q\ {\rm odd}\\d\mid q}}\frac{\mu(q)\mu(q/d)}{\varphi(q)}
\qquad(d\text{ 奇}).
$$

第二项的绝对值至多为 $2(d/\varphi(d))\sum_{u\le Z/d}1/\varphi(u)$，故在有关范围 $\nu_Z(d)\ll(\log(2N))^C$。并且 $V_Z(y)\ll_\varepsilon N^\varepsilon$ 对 $y\ll X$ 一致。

固定 $a_0<a\le j+1$，记 $M=M_{a-1}$、$Y=X/M$。层级的能量差为

$$
T_a(B)-T_{a-1}(B)=\frac M N\sum_h(-1)^h\psi(h/Y)|B(Mh)|^2 .
\tag{5}
$$

展开两个长变量的 $V_Z(Mh+sm)$ 和 $V_Z(Mh+sm')$。对固定的奇除数 $d,e$ 和 $m,m'$，条件 $d\mid Mh+sm$、$e\mid Mh+sm'$ 若相容，则 $h$ 恰走一个模 $l=[d,e]/([d,e],M)$ 的剩余类。$l$ 为奇数，故每走一步 $l$，$(-1)^h$ 变号。由 Poisson 求和，对任意 $A>1$ 以及 $Y/l\ge1$，

$$
\left|\sum_{h\equiv r\bmod l}(-1)^h\psi(h/Y)\right|
\ll_{\psi,A}(Y/l)^{1-A}.
\tag{6}
$$

这是因为频率落在 $(\mathbb Z+1/2)Y/l$ 上。对任意固定 $0<\eta<1$，限制到 $l\le Y^{1-\eta}$ 后，全部这类除数对在 (5) 中的绝对贡献合计为 $O_{f,\psi,\eta,A'}(N^{-A'})$，其中 $A'$ 可任意取。确实 $Y\ge K$，除数对总数至多 $O(X^2)$，而 (6) 的幂次 $A$ 可吸收这项计数、系数和短变量的绝对质量。对所有高阶层级求和也只有 $O(\log N)$ 个层级。

可选取同样等于 1 于 $[1/2,2]$ 的固定 $\psi$，把这一阈值扩大到 $l\le Y/(\log(2N))^3$。具体取 $[0.45,2.05]$ 的指示函数与一个支撑于 $[-0.02,0.02]$ 的概率测度卷积。该测度由均匀分布于 $[-c/i^2,c/i^2]$ 的独立变量求和得到，取 $c$ 足够小。它的 Fourier 变换是 sinc 因子的乘积，前 $\lfloor c'\sqrt{|t|}\rfloor$ 个因子的绝对值均至多 $1/2$（取 $c'>0$ 足够小）。于是 $\psi$ 光滑且 $|\mathcal F\psi(t)|\ll\exp(-c''\sqrt{|t|})$。在 Poisson 公式中，若 $Y/l\ge(\log(2N))^3$，这一衰减可吸收任意固定次幂的 $N$。

还可删去 $m=m'$ 和具有大公因子的长除数对。同一次采样的对角 $m=m'$ 在 (5) 中绝对质量为 $O_\varepsilon(KN^{-1+\varepsilon})$。对 $m\ne m'$，若 $g=(d,e)$，则 $g\mid(m-m')$，故 $g\ll_f N$。固定 $h$ 后，两条 $g$ 整除条件将 $m,m'$ 放在同一个模 $g$ 的类中。对每组 $(h,m,m')$，长除数对数至多为 $\tau(Mh+sm)\tau(Mh+sm')\ll_\varepsilon N^\varepsilon$。因此所有 $g>G$ 的除数对对一个层级的绝对贡献为

$$
\ll_{f,\varepsilon} KN^{-2+\varepsilon}
\sum_{G<g\ll_f N}(1+N/g)^2
\ll_{f,\varepsilon} KN^\varepsilon(G^{-1}+N^{-1}).
$$

取 $G=KN^\eta$ 就有幂节省。这个删去法只用到短变量的范围和除数函数上界。

最高层的 $M=N/2$、$Y=2K$。选用上述 $\psi$ 后，待估计的是 (5) 中 $[d,e]/([d,e],M)>2K/(\log(2N))^3$ 且 $(d,e)\le KN^\eta$ 的带符号除数和，以及其他层级上对应的和。记短变量权重为 $A_m=f(m/N)e(vm/N)V_Z(m)$，则第 $a$ 层保留的精确和为

$$
\frac{M}{N^3\mathfrak S(N)^2}
\sum_{\substack{m,m'\ {\rm odd}\\m\ne m'}} A_m\overline{A_{m'}}
\sum_{\substack{d,e\ {\rm odd}\\(d,e)\le KN^\eta\\l>Y/(\log(2N))^3\\\text{条件相容}}}
 \nu_Z(d)\nu_Z(e)\,\mathcal A_{Y,l}(r),
\qquad
\mathcal A_{Y,l}(r)=\sum_{h\equiv r\bmod l}(-1)^h\psi(h/Y).
$$

内层只需取 $d,e\ll X$，$r$ 由两条整除条件确定。用实线约定 $\widehat\psi(t)=\int\psi(x)e(-tx)\,dx$，核的显式形式为

$$
\mathcal A_{Y,l}(r)=(-1)^r\frac Yl
\sum_{k\in\mathbb Z} e((k+1/2)r/l)\widehat\psi((k+1/2)Y/l).
$$

长周期时，一个类可能仅落入一两个采样点，(6) 不再给出节省。当前推导保留了真实除数系数的符号，但尚未证明剩余总和为 $o(1/\log N)$，也尚未形式化为 Lean。

将 Ramanujan 截断增大后，短变量的字符均方可再剔除至少有一个长除数不超过 $N^{7/25}$ 的项，包括长周期内的这部分。[中小除数的统一幂节省](S-FOUR-PRIME-DIVISOR-RANGE.md)
