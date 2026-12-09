# 按合并模数和短素数间距分块

沿用[匹配项的剩余类](S-FOUR-PRIME-MATCHED-CRT.md)的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$ 和窗口 $\psi$。本笔记在 Dirichlet GRH 下从每个合并模数与短素数间距块中剔除所有含素数同余类主项的部分。再用调制均方处理剩余类误差的乘积，可剔除合并模数不超过 $N$ 除以充分大对数幂的整段。余下的大模数块仍需证明带符号相消。

## 块的定义和按间距截去大公因子

令 $n=Mh$、$Y=X/M$，其中 $M$ 是二进采样模数，最高阶为 $M=N/2$。固定 $s=\pm1$。按

$$
L<[d,e]\le2L,\qquad J<|p-p'|\le2J
$$

分块，保留 $D<d,e\le C_fX$、$d\mid n+sp$、$e\mid n+sp'$。这里 $C_f$ 是足够大的固定上界，短素数位于 $f$ 的支撑。把该块的加权匹配项记为 $\Delta_{M,L,J}$，沿用归一化 $M/(N^3\mathfrak S(N)^2)$、$\psi(h/Y)$、$(-1)^h$ 和调制核 $\sum_{|v|\le R}w_ve(v(p-p')/N)$。

若 $g=(d,e)>G$，则 $g\mid(p-p')$，故 $g\le2J$。对每个固定 $n$，两短变量在同一个模 $g$ 的类中。可先数第一个变量，再数第二个变量在间距窗内的落点，因此整数对数至多为 $O_f((1+N/g)J/g)$。原长变量的除数重数、对数权与调制核用 $N^\varepsilon$ 吸收，得到

$$
|\Delta_{M,L,J}(g>G)|\ll_{f,\psi,\varepsilon}
N^\varepsilon\left(\frac{KJ}{NG}+\frac{KJ}{N^2}\right).
\tag{1}
$$

这对所有采样模数一致，因为 $(M/N)\sum_h\psi(h/Y)\ll K$。特别地，$[d,e]\le2L$ 强制 $g\ge D^2/(2L)$，所以 $LJ\le N^{89/50-\delta}$ 的块可用绝对计数剔除，$\delta>0$ 固定。对 $J\asymp N^{9/10}$，例如可剔除 $L\le N^{22/25-\delta}$。这个局部界随短素数间距变化。

## 合并模数截断下的一侧 Möbius 和

对每个固定的 $n,d$，考虑

$$
S(n,d;L,G)=
\sum_{\substack{D<e\le C_fX\\ L<[d,e]\le2L\\(d,e)\le G}}
\frac{\mu(e)\log e}{\varphi(e)}\mathbf1_{(e,n)=1}.
$$

在 RH 下有一致界

$$
|S(n,d;L,G)|\ll_\varepsilon N^\varepsilon D^{-1/2}.
\tag{2}
$$

证明固定 $g=(d,e)$，写 $e=gb$。只需计 $(g,n)=1$ 且 $\mu(g)\ne0$ 的 $g\mid d$。由于 $\mu(e)$ 支撑于平方自由数，$b$ 与 $g$ 互素；再结合精确的公因子条件，可把两条要求写成 $(b,dn)=1$。此时 $[d,e]=db$，因此 $b$ 落在 $D/g<b\le C_fX/g$ 和 $L/d<b\le2L/d$ 的交区间，权重为 $\mu(g)\mu(b)\log(gb)/(\varphi(g)\varphi(b))$。

对 $q=dn$ 使用 Dirichlet 卷积

$$
\mu(b)\mathbf1_{(b,q)=1}\frac b{\varphi(b)}=(\mu*g_q)(b).
$$

局部级数在 $p\nmid q$ 时为
$(1-\frac p{p-1}p^{-z})/(1-p^{-z})$，在 $p\mid q$ 时为 $(1-p^{-z})^{-1}$，因而 $\sum_{u\ge1}|g_q(u)|/\sqrt u\ll_\varepsilon N^\varepsilon$。由 RH 下的 Mertens 界和 $1/\zeta(1)=0$，$\sum_{m>B}\mu(m)/m\ll_\varepsilon(1+B)^{-1/2+\varepsilon}$。卷开后，对任一 $B<b\le B'$ 的区间用此界和分部求和，可得

$$
\sum_{\substack{B<b\le B'\\(b,q)=1}}
 \frac{\mu(b)\log(gb)}{\varphi(b)}\ll_\varepsilon N^\varepsilon B^{-1/2}
\qquad(0<B<B'\ll X).
$$

取 $B\ge D/g$，再乘 $1/\varphi(g)$ 并对 $g\mid d$ 求和，得 (2)。从而合并模数的硬截断仍允许不同 $e$ 的 Möbius 权相消。

## 在截断块内中心化短素数

短变量坐标记为 $u=p/N$。令

$$
P_{n,d}=\sum_{\substack{p\ {\rm prime}\\p\equiv-sn\bmod d}}
 \log p\, f(p/N)\,\delta_{p/N},
\qquad
T_{n,d}=\frac{N}{\varphi(d)}\mathbf1_{(n,d)=1}\,f(u)\,du,\qquad
E_{n,d}=P_{n,d}-T_{n,d}.
$$

考虑任意有界的短变量双线性核 $\mathcal K(u,u')$，其上界为对数次幂，并且在真素数对上等于该间距块的调制核。可以直接采用硬间距指示函数乘调制核，也可以采用下节的三角多项式延拓。记积分配对为 $\langle\mathcal K,P_{n,d}\otimes P_{n,e}\rangle$。

把 $P_{n,d}\otimes P_{n,e}$ 换为 $E_{n,d}\otimes E_{n,e}$ 时，差等于

$$
P_{n,d}\otimes T_{n,e}+T_{n,d}\otimes P_{n,e}-T_{n,d}\otimes T_{n,e}.
$$

例如第一项中，$T_{n,e}$ 的 $e$ 依赖只在 $N\mathbf1_{(n,e)=1}/\varphi(e)$，可先按 (2) 对 $e$ 求和。再用

$$
\sum_{D<d\le C_fX}\log d\,\|P_{n,d}\|_{\rm TV}
\ll_\varepsilon N^{1+\varepsilon},
\qquad
\sum_{D<d\le C_fX}\log d\,\|T_{n,d}\|_{\rm TV}
\ll_\varepsilon N^{1+\varepsilon}.
$$

第一式来自每个 $n+sp$ 至多有 $\tau(n+sp)$ 个除数，第二式用 $\sum_{d\le C_fX}1/\varphi(d)$ 的对数界。其余两项同样处理。除去 $N^2\mathfrak S(N)^2$ 后，三个项每落点合计为 $O_\varepsilon(N^\varepsilon D^{-1/2})$，带符号的采样和为

$$
O_{f,\psi,\varepsilon}\!\left(N^\varepsilon K D^{-1/2}\right)
=O_{f,\psi,\varepsilon}(N^{-9/200+\varepsilon}).
\tag{3}
$$

这里的节省来自一个除数的 Möbius 尾和，可在每个 $L,J$ 块内取得，且可保留公因子上限 $G$。因此剩余目标可改写为两侧均取同余类误差的乘积。

## 合并模数不超过 \(N\) 除以对数幂时的加权界

在模 $N$ 的整数剩余类上，写短素数间距的硬指示函数为 $G_J(j)=\mathbf1_{J<|j|\le2J}$，其中 $j$ 取居中的代表。其离散 Fourier 系数满足 $|\widehat G_J(m)|\ll(1+|m|)^{-1}$，由几何级数求和得到。在点差上乘 $\sum_{|v|\le R}w_ve(vj/N)$ 后，得到系数 $c_{J,m}$，满足

$$
|c_{J,m}|\ll\frac{\log(2N)}{1+|m|}.
$$

这是两个倒距离权在循环群上的卷积界。用相同系数定义实坐标上的三角多项式 $\mathcal K_J(u,u')=\sum_m c_{J,m}e(m(u-u'))$。它在真实短素数对上具有所需的精确硬截断，且整体上界为 $O((\log(2N))^2)$。

设 $E_{n,d}(m)$ 是上节误差测度的 Fourier 积分。由[调制加权的字符均方](S-FOUR-PRIME-LARGE-DIVISORS.md#对调制也作均方)，对所有 $d\le C_f X$ 有

$$
\sum_{r\bmod d}\sum_{|m|\le N/2}
\frac{|E_d(r;m)|^2}{1+|m|}
\ll_f N(\log(2N))^C.
$$

这里 $E_{n,d}(m)=E_d(-sn\bmod d;m)$。将原调制范围扩大到 $N/2$ 仍只涉及多项式大小的调制与零点高度。采样 $n=Mh$ 时，给定剩余类出现 $O_\psi(1+Y/d)$ 次，因为 $d$ 为奇数、$(M,d)$ 有固定上界。对 $h,m$ 作 Cauchy–Schwarz，两个除数固定时，中心化乘积的加权和绝对值至多为

$$
O_{f,\psi}\left(N(\log(2N))^C
 \sqrt{(1+Y/d)(1+Y/e)}\right).
$$

现在 $d,e>D$，而 $[d,e]\in(L,2L]$ 的有序除数对数至多为
$\sum_{L<\ell\le2L}\tau(\ell)^2\ll L(\log(2L))^3$。换回归一化后，该块的中心化带符号和满足

$$
|\Delta^{EE}_{M,L,J}|
\ll_{f,\psi}(\log(2N))^C
 \left(\frac{ML}{N^2}+\frac{KL}{ND}\right).
\tag{4}
$$

式 (4) 对全部间距块及全部二进层级同时有效，且绝对值界可保留 $(-1)^h$。任给固定 $B>0$，取充分大的固定 $A$，即可从所有 $\ell\le N/(\log(2N))^A$ 的块取得 $O((\log(2N))^{-B})$ 的上界，连同 $O((\log N)^3)$ 个层级、合并模数与间距块也能加总。主项和混合项则已由 (3) 剔除。对 $L\le N^{1-\delta}$，(4) 直接给出幂节省。

对其他层级，还可在上述 Cauchy–Schwarz 界中利用 $de\ge[d,e]>L$。展开两个平方根后，用 $Y/\sqrt{de}\le Y/\sqrt L$ 控制双偏移项，得

$$
|\Delta^{EE}_{M,L,J}|\ll_{f,\psi}(\log(2N))^C
\left[\frac{ML}{N^2}\left(1+\sqrt{\frac{Y}{D}}\right)
      +\frac{K\sqrt L}{N}\right].
\tag{5}
$$

例如 $M\le N^{1/4}$ 的层级可把幂节省扩到 $L\le N^{3/2}$，三项的指数分别至多为 $-1/4,-1/50,-1/20$。在最高阶，首项仍限制合并模数的上限。

最高阶留下的是 $\ell>N/(\log(2N))^A$ 的双同余类误差，其余层级可按 (4)、(5) 分别剔除已覆盖的块。式 (2) 估计了同余类主项中的 Möbius 相消，两个真实剩余类误差的带符号联合相关仍待控制。最高阶及 $2M>N^{9/50}$ 的总加权趋零尚未证出。以上推导尚未形式化为 Lean。

互补因子较小时，可在保留合并模数和硬间距的前提下，剔除短素数权的 Vaughan 小因子项。[大合并模数块中的短素数因子](S-FOUR-PRIME-LCM-PRIME-FACTORS.md)
