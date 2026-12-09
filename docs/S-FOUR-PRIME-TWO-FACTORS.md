# 最高阶能量差里的小因子卷积

沿用[真实短素数的归约](S-FOUR-PRIME-PRIME-WEIGHT.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、$D=\lfloor N^{49/100}\rfloor$、第二个 bump $f$、$w_v=(1+|v|)^{-1}$ 和光滑窗 $\psi$。在 Dirichlet GRH 下，对互补因子 $t\le N^{27/100}$，可从真实短素数的那一侧消去由两个小 Möbius 因子生成的卷积项。加权平方误差在最高阶及其他二进采样模数上都至多为 $O_\varepsilon(N^{-1/50+\varepsilon})$。

## 最高阶的和

对偶数落点 $n\asymp X$、$s=\pm1$，写

$$
B_v(n)=
\frac{1}{N\mathfrak S(N)}
\sum_{p\ {\rm prime}}\log p\, f(p/N)e(vp/N)
 \sum_{\substack{td=n+sp\\d>D}}-\mu(d)\log d .
$$

对 $M$ 为二进采样模数，记 $Y=X/M$，并写能量

$$
\mathcal E_M(B)=\frac{M}{N}\sum_h\psi(h/Y)
 \sum_{|v|\le R} w_v|B_v(Mh)|^2.
$$

最高阶 $M=N/2$ 的贡献为

$$
\mathcal E_N(B)-\mathcal E_{N/2}(B)
=\frac12\sum_h(-1)^h\psi(h/(2K))\sum_{|v|\le R}w_v|B_v(Nh/2)|^2.
\tag{1}
$$

展开平方时，两组条件是 $td=N h/2+sp$、$ue=N h/2+sp'$。下文先在平方前处理一边的 $\mu(d)$，因而同时处理展开后的两侧。无需把 $(-1)^h$ 换成另一种权重。

## Möbius 卷积恒等式

令 $U=\lfloor N^{11/100}\rfloor$，$T=\lfloor N^{27/100}\rfloor$，$Q=TU^2\le N^{49/100}$。写 $A=\mu\mathbf 1_{[1,U]}$、$C=\mu\mathbf 1_{(U,\infty)}$。由 $\mu*\mathbf1=\mathbf1_{\{1\}}$，

$$
\mu=2A-A*A*\mathbf1+C*C*\mathbf1 .
$$

对 $t\le T$，条件 $td=n+sp$ 已保证 $d>D$ 且 $d>U$，所以 $2A(d)=0$。证明 $A*A*\mathbf1$ 的贡献有上述平方节省后，就可把这一段的 $\mu(d)$ 换成

$$
(C*C*\mathbf1)(d)=
\sum_{\substack{abk=d\\a,b>U}}\mu(a)\mu(b).
\tag{2}
$$

固定 $t,a,b$，小因子卷积中的素数恰好满足 $p\equiv-sn\pmod{tab}$。此外 $\log d=\log(n/t)+O_f(K^{-1})$。保留后面的 $O_f(K^{-1})$ 项时，所有除数三元组可用除数函数的 $N^\varepsilon$ 界吸收，归一化后点态误差是 $O_\varepsilon(N^\varepsilon/K)$，故加权平方误差是 $O_\varepsilon(N^\varepsilon/K)$。因此以下用 $\log(n/t)$。

## 短素数的剩余类误差

对奇数 $q$，设

$$
P_q(r;v)=\sum_{\substack{p\ {\rm prime}\\p\equiv r\bmod q}}
 \log p\, f(p/N)e(vp/N),\qquad
E_q(r;v)=P_q(r;v)-\frac{NJ_v}{\varphi(q)}\mathbf1_{(r,q)=1},
\qquad J_v=\int f(x)e(vx)\,dx .
$$

由[调制加权的字符均方](S-FOUR-PRIME-LARGE-DIVISORS.md#对调制也作均方)及剩余类 Parseval，

$$
\sum_{|v|\le R} w_v\sum_{r\bmod q}|E_q(r;v)|^2
\ll_f N(\log(2N))^C.
\tag{3}
$$

这里可将 von Mangoldt 和换成真素数和。所有真素数幂的绝对质量为 $O(\sqrt{N}(\log(2N))^C)$，把其贡献先对剩余类求绝对和再平方即足以保留 (3)。

对每个 $q=tab\le Q$，同模数的系数可先合并，其绝对值至多为 $O_\varepsilon(N^\varepsilon)$。随着 $n=Mh$ 变化，$-sMh\bmod q$ 的每个值在窗中出现次数为 $O_\psi(1+Y/q)$，因为 $q$ 为奇数且 $(M,q)\le15015$。按模数使用 Minkowski，再用 (3)，归一化后这些误差对 $\mathcal E_M$ 的平方范数贡献至多为

$$
O_{f,\psi,\varepsilon}\left(
 \frac{KN^\varepsilon}{N}
 \left(\sum_{q\le Q}\sqrt{1/q+1/Y}\right)^2
 \right)
\ll_{f,\psi,\varepsilon}N^\varepsilon\,\frac{KQ+Q^2}{N}.
\tag{4}
$$

## 主项中的双 Möbius 相消

对固定 $t\le T$ 和偶数落点 $n$，需要估计

$$
\sum_{a,b\le U}\frac{\mu(a)\mu(b)}{\varphi(tab)}
 \mathbf1_{(tab,n)=1}.
\tag{5}
$$

$t$ 与 $n$ 不互素时 (5) 为零。其余情形令

$$
\alpha(a,b)=
\mu(a)\mu(b)\mathbf1_{(ab,n)=1}\,\frac{\varphi(t)ab}{\varphi(tab)} .
$$

这是双变量乘性函数。其 Dirichlet 级数为

$$
\sum_{a,b\ge1}\frac{\alpha(a,b)}{a^z b^w}
=\frac{\mathcal G(z,w)}{\zeta(z)\zeta(w)}.
$$

取局部变量 $x=p^{-z},\,y=p^{-w}$。$\mathcal G$ 的局部因子在 $p\mid n$ 时为 $(1-x)^{-1}(1-y)^{-1}$，在 $p\mid t$ 时为 1。其余素数处的因子为

$$
1-\frac{1}{p-1}\frac{x+y-xy}{(1-x)(1-y)} .
$$

这一因子来自未除去 $(1-x)(1-y)$ 时的多项式 $1-\frac{p}{p-1}(x+y-xy)$。记 $\mathcal G$ 的双 Dirichlet 系数为 $g(r,\ell)$。在两坐标的实部都为 $1/2$ 时，非例外素数的绝对系数范数为 $1+O(p^{-3/2})$，故

$$
\sum_{r,\ell\ge1}\frac{|g(r,\ell)|}{\sqrt{r\ell}}\ll_\varepsilon n^\varepsilon .
$$

对 $p\mid n$，用有限积 $\prod_{p\mid n}(1-p^{-1/2})^{-2}\ll_\varepsilon n^\varepsilon$。RH 下 $\sum_{k\le L}\mu(k)/k\ll_\varepsilon L^{-1/2+\varepsilon}$，由 Mertens 和的平方根界分部求和及 $1/\zeta(1)=0$ 得到。对两个坐标分别用这个界，

$$
\begin{aligned}
\sum_{a,b\le U}\frac{\alpha(a,b)}{ab}
&=\sum_{r,\ell\le U}\frac{g(r,\ell)}{r\ell}
 \sum_{a'\le U/r}\frac{\mu(a')}{a'}
 \sum_{b'\le U/\ell}\frac{\mu(b')}{b'}\\
&\ll_\varepsilon N^\varepsilon U^{-1}.
\end{aligned}
$$

因此 (5) 为 $O_\varepsilon(N^\varepsilon/(U\varphi(t)))$。$n$ 为偶数时主项中的互素条件也已排除偶数 $a,b$。对 $t\le T$ 求和并乘 $\log(n/t)$，因为 $\sum_{t\le T}1/\varphi(t)\ll(\log(2T))^C$，整个归一化主项为 $O_\varepsilon(N^\varepsilon |J_v|/U)$。其加权平方误差至多为 $O_\varepsilon(N^\varepsilon K/U^2)$。

## 加总与余下的带符号相关

合并 (4) 与主项，得到用 (2) 替换时，每个二进采样模数的加权平方误差至多为

$$
O_{f,\psi,\varepsilon}\left(
 N^\varepsilon\left[\frac{KQ+Q^2}{N}+\frac K{U^2}+\frac1K\right]\right)
=O_{f,\psi,\varepsilon}(N^{-1/50+\varepsilon}).
$$

此界对最高阶的 $M=N/2$ 与 $2M=N$ 都适用，也适用于其他二进层级。可逐层比较能量平方根，高阶差的总和可直接望远镜化到最高层与低阶截点；后者沿用已有幂节省。因而硬距离段的加权趋零仍可用替换后的最高层平方和判定。

在 $|v|\ge N^{19/100}$ 的调制范围还可直接控制替换造成的带符号能量差。对固定 $n$，原系数与替换后系数均为模 $N$ 的 Fourier 变换，短变量系数由 $N^\varepsilon$ 控制。Parseval 给出这段调制的两份加权能量各至多为 $O_\varepsilon(KN^{-19/100+\varepsilon})$。与上面的替换平方误差作 Cauchy–Schwarz，最高阶及每个二进层级在该调制范围的带符号差值均改变至多 $O_\varepsilon(N^{-1/200+\varepsilon})$。层级数为 $O(\log N)$，总误差仍有幂节省。

还可略去 $n+sp$ 有平方因子 $g^2$、$g>U$ 的采样。固定 $n$，这样的 $p$ 总数至多为

$$
\sum_{U<g\ll \sqrt X} O_f(1+N/g^2)
\ll_f \sqrt X+N/U.
$$

除数系数由 $N^\varepsilon$ 吸收，故去掉它们的加权平方误差为 $O_\varepsilon(N^\varepsilon K(X/N^2+U^{-2}))$，也有幂节省。特别地，(2) 中 $(a,b)>U$ 的项可一起去掉。

现在对 $t\le T$ 的一侧，剩余的是 $abt k=Mh+sp$、$a,b>U$，系数为 $\mu(a)\mu(b)\log(abk)$。另一侧同理。对 $t>T$ 仍保留原来的长除数权重。以上估计了含两个小因子的卷积项和大平方因子项，尚未估计剩余长因子与真实素数在 $(-1)^h$ 下的联合相关，也未证明最高阶能量差或总的加权项趋零。推导尚未形式化为 Lean。

固定长因子切点后，还可删除 $tab\le N^{49/100}$ 的整段；也可采用随 $t$ 变化的切点，使两个因子均大于 $\lfloor\sqrt{Q/t}\rfloor$。[长因子合成模数的截断](S-FOUR-PRIME-PRODUCT-CUTOFF.md)
