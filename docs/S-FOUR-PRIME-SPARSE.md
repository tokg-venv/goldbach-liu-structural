# 倍增族上的稀疏圆法估计

固定第二个 bump $f$，取 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$L=\max(9,\lceil K/2\rceil)$，并设

$$
P=\lfloor N^{7/50}\rfloor,\qquad R=\lfloor N^{21/100}\rfloor,\qquad Q=\lfloor N^{1/4}\rfloor,\qquad X=NK.
$$

在 Dirichlet GRH 下，对 $|v|\le R$ 和 $s=\pm1$ 一致成立下述估计。分母不超过 $P$ 的内层主弧误差，直接限制到 $n=hN$ 后的平方和为 $O_{f,\varepsilon}(N^{-3/50+\varepsilon})$，这里已扣除对应的截断主项。把分母不超过 $Q$ 的显式主项都扣除后，余下部分的取样平方和可归结为高阶 $2$-幂平移的相关。低阶平移总和已有幂节省。

## 主弧在取样上的频率重合

在 $\mathbb T=\mathbb R/\mathbb Z$ 上写 $e(u)=e^{2\pi i u}$，取固定的 $W\in C_c^\infty((0,\infty))$，在 $[1/4,3]$ 上为 1。定义

$$
 A_v(\alpha)=\sum_m\Lambda(m)f(m/N)e((\alpha+v/N)m),\quad
 B(\alpha)=\sum_n\Lambda(n)W(n/X)e(\alpha n),\quad
 F_{s,v}(\alpha)=A_v(-s\alpha)B(\alpha).
$$

中心化系数为

$$
E_{s,v}(N,h)
=\frac{\widehat F_{s,v}(hN)}{N\mathfrak S(N)}
 -\frac{\mathfrak S(hN)}{\mathfrak S(N)}\int f(x)e(vx)\,dx
 +O_f(N^{-1}\log^3(2N)).
$$

这里 $L\le h<2K$，$W((hN+sm)/X)=1$。误差项恢复 $(m,N)=1$ 的条件，与[中心化分支](S-CENTERED-BRANCHES.md)的定义一致。帽号在圆周上取 $\widehat F(n)=\int F(\alpha)e(-n\alpha)\,d\alpha$。

取 $q\le Q$ 的宽弧 $|\alpha-a/q|\le4Q/N$，其中 $q\le P$ 且 $|\alpha-a/q|\le4R/N$ 的部分称为内层弧。宽弧互不相交，因为 $Q^3=o(N)$。在弧上设 $t=N(\alpha-a/q)$。积分核变为 $e(-hNa/q)e(-ht)$。固定 $t$ 后，第二个因子不改变关于 $h$ 的平方和，第一个因子需要按 $\theta=Na/q\bmod1$ 合并。

设 $g_q=(N,q)$、$r=q/g_q$。则 $\theta=b/r$ 已是既约分数。对每个固定的 $q$，给定 $b/r$ 最多对应 $g_q$ 个 $a$，因为 $N/g_q$ 在模 $r$ 下可逆。这里 $g_q=2^\ell d$，$d$ 为 $15015$ 的因子，故给定 $r$ 时至多有 $O(\log(2P))$ 个 $q\le P$。对任意弧系数 $z_{q,a}$，先在相同 $q$ 的原像上用 Cauchy–Schwarz，再对同一个 $r$ 下的 $q$ 用 Cauchy–Schwarz，得到

$$
\sum_\theta\left|\sum_{a/q\mapsto\theta,\,q\le P}z_{q,a}\right|^2
\ll \log(2P)\sum_{q\le P}g_q\sum_{a\bmod q}^{*}|z_{q,a}|^2.
\tag{1}
$$

若只计平方自由的 $q$，则 $g_q\mid30030$，每个 $\theta$ 的原像数有固定上界。于是 (1) 中的 $g_q$ 和对数因子均可去掉。对一般 $q$，双误差项将用到

$$
\sum_{q\le P}g_q q\varphi(q)
\le P^2\sum_{g\mid N,\,g\le P}g\lfloor P/g\rfloor
\ll P^3\log(2P).
\tag{2}
$$

不同的 $\theta$ 仍是分母不超过 $P$ 的有理数，圆周间距至少为 $P^{-2}$，所以在 $[L,2K)$ 上的加性大筛常数为 $O(K+P^2)$。

## 主弧误差的幂节省

记 $c(q)=\mu(q)/\varphi(q)$，在本节用 $\mathcal F b(u)=\int b(x)e(ux)\,dx$。用[光滑扭曲显式公式](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)，两项主近似为

$$
A_0=c(q)N\mathcal F f(-st+v),\qquad B_0=c(q)X\mathcal F W(Kt).
$$

记短、长和误差为 $a_1=A_v(-s\alpha)-A_0$、$b_1=B(\alpha)-B_0$。省略对数因子后，一致有 $|a_1|\ll_f\sqrt{qN(1+|-st+v|)}$、$|b_1|\ll_W\sqrt{qX(1+K|t|)}$。对每个固定的 $q,t$，还可在既约分子 $a$ 上用 Parseval。以长度 $Y$、弧偏移 $\xi$ 的素数和为例，在模 $q$ 的单位群上，误差的字符展开系数为 $\tau(\bar\chi)E_\chi/\varphi(q)$，其中 $E_\chi$ 是扣除主字符主项后的字符和。GRH 显式公式给出 $|E_\chi|^2\ll Y(1+Y|\xi|)(\log(2N))^C$。由 $\sum_\chi|\tau(\bar\chi)|^2=\varphi(q)^2$，在 $a$ 上求和后，误差平方和至多为 $O(\varphi(q)Y(1+Y|\xi|)(\log(2N))^C)$。不与 $q$ 互素的素数幂误差也在此界内。取 $Y=N$ 或 $X$，短、长两个误差的分子平均平方比各自的逐点界都少一个因子 $q$。

对每个 $t$ 先合并相同的 $\theta$ 并用大筛，再对 $t$ 用 Minkowski 不等式。归一化与变量替换合计给出因子 $1/(N^2\mathfrak S(N))$。下表是内层弧误差在取样上的平方和，省略固定次幂的对数因子。

| 弧上乘积项 | 平方和上界 | $N$ 的指数 |
|---|---|---|
| $a_1B_0$ | $(K+P^2)R/N$ | $-51/100$ |
| $A_0b_1$ | $(K+P^2)K^2R/N$ | $-11/100$ |
| $a_1b_1$ | $(K+P^2)P^3K^2R^4/N^2$ | $-3/50$ |

前两行用平方自由情形的 (1) 以及 $\sum_{q\le P}1/\varphi(q)\ll(\log(2P))^2$。第一行还用 $\int|\mathcal F W(Kt)|\,dt\ll K^{-1}$。第二行令 $u=-st+v$，用 $1+K|t|\ll KR(1+|u|)$ 和 $\int|\mathcal F f(u)|(1+|u|)^{1/2}\,du\ll_f1$。第三行对一个误差用逐点界，对另一个用分子均方界。在积分前，乘积系数的平方和至多为 $O_f(q\varphi(q)(KR/N)^2(\log(2N))^C)$。合并后用 (1)、(2)，并积分 $|t|\le4R$。$\mathfrak S(N)$ 一致远离零。

主项 $A_0B_0$ 的局部积分可延伸到整条 $t$ 轴，任意幂精度成立，因为 $K|t|\ge4KR$ 时 $\mathcal F W(Kt)$ 快速衰减。Fourier 反演给出连续因子 $\int f(x)e(vx)W((h+sx)/K)\,dx=\int f(x)e(vx)\,dx$。对 $q\le Y$ 的弧求和后，得到 $\sum_{q\le Y}\mu(q)^2c_q(hN)/\varphi(q)^2$，其中 $c_q(hN)$ 是 Ramanujan 和。由[奇异级数绝对尾界](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)，只取 $Y=P$ 并与完整主项相比时，还需加上 $O_{f,\varepsilon}(KP^{-2}N^\varepsilon)=O_{f,\varepsilon}(N^{-2/25+\varepsilon})$ 的平方和。取 $Y=Q$ 时该尾项降为 $O_{f,\varepsilon}(N^{-3/10+\varepsilon})$。

## 剩余误差只需控制高阶平移

定义圆周函数 $H=H_{s,v}$。在内层弧上令 $H=0$，在其余宽弧上令 $H=(F_{s,v}-A_0B_0)/(N\mathfrak S(N))$，在宽弧外令 $H=F_{s,v}/(N\mathfrak S(N))$。上面的稀疏主弧界与 $Y=Q$ 的主项截尾给出

$$
 E_{s,v}(N,h)=\widehat H(hN)+r_{s,v}(h),\qquad
 \sum_{L\le h<2K}|r_{s,v}(h)|^2\ll_{f,\varepsilon} N^{-3/50+\varepsilon}.
\tag{3}
$$

在宽弧外，$-s\alpha+v/N$ 有分母处于 $(Q,N/Q]$ 的 Dirichlet 逼近，否则分母至多 $Q$ 的逼近会把 $\alpha$ 落在宽弧内。由 [Vaughan 界及长和的 Parseval 估计](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)，弧外对 $\|H\|_2^2/N$ 的贡献至多为 $O_f(KQ^{-1}(\log(2N))^C)$。对宽弧上的三个误差乘积，用分子均方界并积分平方，$\int|B_0|^2\,d\alpha\ll X/\varphi(q)^2$，$\int|A_0|^2\,d\alpha\ll_f N/\varphi(q)^2$。单误差项对 $q$ 求和只剩 $\sum_{q\le Q}1/\varphi(q)$。两个误差相乘时，用一个逐点界和一个分子均方界，弧长为 $8Q/N$，对 $q$ 求和用 $\sum_{q\le Q}q\varphi(q)\ll Q^3$。合起来得到

$$
\frac{\|H\|_2^2}{N}
\ll_f\left(\frac K Q+\frac{KQ}{N}+\frac{K^2Q}{N}+\frac{K^2Q^6}{N^2}\right)(\log(2N))^C
\ll_f N^{-1/20}(\log(2N))^C.
\tag{4}
$$

为保留 $h$ 的区间限制，取非负 $\psi\in C_c^\infty((1/3,3))$，在 $[1/2,2]$ 上为 1，设 $D_K(u)=K\int_{\mathbb R}\psi(x)e(Kxu)\,dx$。由光滑性，$\int_{\mathbb R}|D_K(u)|\,du\ll_\psi1$。写

$$
C_H(t)=\int_{\mathbb T} H(\alpha)\overline{H(\alpha+t)}\,d\alpha.
$$

展开 $C_H(t)=\sum_n|\widehat H(n)|^2e(-nt)$。对 $r=0,\ldots,N-1$ 平均消去 $N\nmid n$ 的项，再对 $u$ 作 Fourier 反演，得到精确恒等式

$$
\sum_h\psi(h/K)|\widehat H(hN)|^2
=\frac1N\sum_{r=0}^{N-1}\int_{\mathbb R}D_K(u)
                   C_H((r+u)/N)\,du.
\tag{5}
$$

设 $d_2(r)$ 是 $r/N$ 在 $2$-幂分量中的阶，即 $2^{j+1}/(2^{j+1},r)$。对任意 $0<\delta<1/20$，满足 $d_2(r)\le N^\delta$ 的 $r$ 至多有 $15015N^\delta$ 个。由 $|C_H(t)|\le\|H\|_2^2$ 和 (4)，这些平移在 (5) 中的总绝对贡献至多为 $O_{f,\psi}(N^{-1/20+\delta}(\log(2N))^C)$。这也盖住了 $r=0$ 的项。

高阶部分还能精确写成相邻二进同余类的能量差。令 $M_a=15015\cdot2^a$，$0\le a\le j+1$，记 $p_n=\psi(n/(NK))|\widehat H(n)|^2$。在 (5) 中只对 $d_2(r)\le2^a$ 求和，平移 $r/N$ 正好走遍 $\ell/M_a$，因此所得总和为 $(M_a/N)\sum_{M_a\mid n}p_n$。对 $1\le a\le j+1$ 取相邻两项之差，阶恰为 $2^a$ 的平移贡献为

$$
\frac{M_{a-1}}N\left(
\sum_{n\equiv0\bmod M_a}p_n-\sum_{n\equiv M_{a-1}\bmod M_a}p_n
\right).
\tag{6}
$$

当 $2^a>N^\delta$ 时，(6) 给出需要控制的两个实际剩余系数能量。这个等式也保留了 $n\asymp NK$ 的光滑限制。

因此，若能对 $|v|\le R$、$s=\pm1$ 一致地证明 (5) 右侧中 $d_2(r)>N^\delta$ 的带符号总和为 $o(1/\log R)$，则由 (3) 和硬距离段的 Fourier 收缩，可把稠密平均的趋零结论移回原倍增族。取样相关本身仍需估计。只用 (4) 无法推出这个界，例如 $H(\alpha)=e(h_0N\alpha)$ 在 $h_0/K\in[1/2,2]$ 时虽有 $\|H\|_2^2/N=1/N$，却在 $h_0$ 处留下大小为 1 的取样系数。以上推导尚未形式化为 Lean。

各高阶层级的余项可用两个中心化 von Mangoldt 因子的卷积来估计。展开长变量后，有效合并周期短的除数对可统一剔除。[高阶除数相关](S-FOUR-PRIME-HIGH-SHELLS.md)
