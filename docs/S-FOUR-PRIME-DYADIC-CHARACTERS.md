# 用二进高导子字符处理奇偶差

沿用[最高阶能量差](S-FOUR-PRIME-TWO-FACTORS.md#最高阶的和)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$、真实短素数权重与光滑窗 $\psi$。在 Dirichlet GRH 下，可以把 $(-1)^h$ 写成一个只含二进高导子字符的投影。这个投影消去一段 Fourier 主弧上的带符号能量，适用于两边长除数 $d>D$ 的整个加权平方。余下的弧外积分仍需估计。

## 奇偶投影与第二个字符

令 $M=15015\cdot2^b$，$b\ge2$、$M\le N/2$，并取

$$
U_D(x)=-\sum_{\substack{d\mid x\\ d>D}}\mu(d)\log d,\qquad
B_v(n)=\frac{1}{N\mathfrak S(N)}
 \sum_{p\ {\rm prime}}\log p\,f(p/N)e(vp/N)U_D(n+sp),
\qquad s=\pm1.
$$

这里 $B$ 是此前[真实短素数的完整归约](S-FOUR-PRIME-PRIME-WEIGHT.md)，可在应用其他可忽略块的替换之前使用。对落点 $n=Mh$，需控制

$$
\Delta_M=\frac{M}{N}\sum_h(-1)^h\psi(Mh/X)
  \sum_{|v|\le R}w_v|B_v(Mh)|^2.
\tag{1}
$$

记 $\mathcal X^-_M$ 为模 $2M$ 下满足 $\chi(1+M)=-1$ 的字符。单位群从模 $2M$ 降到模 $M$ 的核为 $\{1,1+M\}$，故 $|\mathcal X^-_M|=\varphi(M)$。对短素数 $p$，足够大的 $N$ 保证 $(p,2M)=1$，因为 $f$ 的支撑离零有正距离而 $2M$ 的素因子固定。若 $x-sp=n$，则

$$
\frac1{\varphi(M)}\sum_{\chi\in\mathcal X^-_M}\chi(x)\overline{\chi(sp)}
=\mathbf1_{M\mid n}(-1)^{n/M}.
\tag{2}
$$

如果 $x$ 不与 $2M$ 互素，左边为零，右边也为零。否则，(2) 只须在两个核元素上核对。每个 $\chi\in\mathcal X^-_M$ 的二进导子恰为 $2^{b+1}$。

在平方的另一侧取任意一个导子恰为 $2^b$ 的字符 $\eta$，诱导到模 $2M$。在 $x'-sp'=n$ 与 $M\mid n$ 时，$\eta(x')\overline{\eta(sp')}=1$。所以在使用 (2) 后，可以在第二侧乘这个因子。这样两侧都使用非主的二进高导子字符。

## 保持落点奇偶的 Fourier 公式

取固定 $W\in C_c^\infty((0,\infty))$，在 $[1/4,4]$ 上为 1。因为 $x=n+sp$，在 (1) 的支撑上 $\psi(n/X)=\psi(x/X)-sp\,\psi'(x/X)/X+O_f(K^{-2})$。在两侧先加入 $W(x/X)$ 和 $W(x'/X)$，这个展开的尾项对 (1) 为 $O_\varepsilon(K^{-1}N^\varepsilon)$，由除数函数界得出。令

$$
\begin{aligned}
A_{\nu,v}^{(i)}(\alpha)
 &=\sum_{p\ {\rm prime}}\log p\,(p/N)^i f(p/N)e(vp/N-s\alpha p)
       \overline{\nu(sp)},\\
L_\nu^{F}(\alpha)
 &=\sum_x U_D(x)\nu(x)F(x/X)e(\alpha x),
\end{aligned}
$$

其中 $i=0,1$，$F$ 为 $W$、$W\psi$ 或 $W\psi'$。用 Fourier 正交强制 $x-sp=x'-sp'$，再用 (2)，得到

$$
\Delta_M
=\frac{M}{N^3\mathfrak S(N)^2\varphi(M)}
 \sum_{\chi\in\mathcal X^-_M}\sum_{|v|\le R}w_v\!
 \int_{\mathbb T}
 \left(A_{\chi,v}^{(0)}L_\chi^{W\psi}
     -\frac{s}{K} A_{\chi,v}^{(1)}L_\chi^{W\psi'}\right)
 \overline{A_{\eta,v}^{(0)}L_\eta^W}\,d\alpha
 +O_\varepsilon(N^\varepsilon/K).
\tag{3}
$$

这个式子保留了最高阶的奇偶权，第二侧的 $\eta$ 是由采样同余关系允许加入的。

## 高导子长和在有理频率附近的平方根界

设 $\nu=\chi$ 或 $\eta$，$\alpha=a/q+\beta$，$(a,q)=1$，且 $v_2(q)<b$。对上述任一固定的 $F$，有

$$
|L_\nu^F(a/q+\beta)|
\ll_{F,\varepsilon}\sqrt{qX}\,N^\varepsilon
        (1+X|\beta|)^{1/2+\varepsilon}
\tag{4}
$$

在 $q,1+X|\beta|\le N^{O(1)}$ 时一致。为证明 (4)，写 $x=g y$，其中 $g$ 为 $x$ 中所有素因子整除 $q$ 的最大因子。将 $\mu(d)$ 的 $q$ 部分写成平方自由的 $c\mid g$，令 $d=c d'$，则 $(d',q)=1$ 且 $d'>D/c$。在单位群上把 $e(ag y/q)$ 展开为模 $q/(q,g)$ 的乘法字符，再诱导到模 $q$。展开系数的绝对和不超过 $\sqrt q$。每个新字符与 $\nu$ 相乘后仍为非主字符，因为它的二进导子低于 $\nu$。

对这个乘积字符 $\xi$，$y$ 上的 Dirichlet 级数是 $L(z,\xi)$ 乘以截断的 Möbius 尾和

$$
\sum_{d'>D/c}\frac{\mu(d')\xi(d')\log(c d')}{(d')^z},
$$

另有绝对值不超过 1 的固定因子和一个整体负号。在 $\Re z=1/2+\delta$ 上，$L(z,\xi)$ 在 Dirichlet GRH 下有次幂界，且没有主字符的极点。截断尾和在同一线上也有次幂界。后者可对移位的倒数 $L$ 函数用 Perron 位移得到带调制的 Möbius 部分和，再用分部求和处理尾部和对数权。导子均至多为 $2Mq$，所以取足够小的 $\delta$ 后，所有损失可记为 $N^\varepsilon(1+|\Im z|)^\varepsilon$。

对光滑因子 $F(gy/X)e(\beta gy)$ 作 Mellin 反演并移到上述直线。若 $B_1=1+X|\beta|$，在对数坐标下其 Mellin 变换的 $L^2$ 范数与乘 $\Im z/B_1$ 后的 $L^2$ 范数均为 $O_F(1)$，这里已提出缩放因子 $(X/g)^z$。用 Cauchy–Schwarz 得带权 $L^1$ 范数 $O_{F,\varepsilon}(B_1^{1/2+\varepsilon})$。最后用

$$
\sum_{g\mid q^\infty}\frac{\tau(g)}{\sqrt g}
=\prod_{p\mid q}(1-p^{-1/2})^{-2}\ll_\varepsilon N^\varepsilon
$$

即得 (4)。

## 主弧带符号差的估计

取

$$
P_M=\min\bigl(\lfloor N^{8/25}\rfloor,2^{b-1}\bigr),
\qquad B_0=N^{1/100}.
$$

令 $\mathfrak A_M$ 为既约 $a/q$、$q\le P_M$ 上宽度 $|\alpha-a/q|\le B_0/X$ 的弧的并集。这些分母满足 $v_2(q)<b$。在弧上，$N|\beta|\le B_0/K=o(1)$。展开短素数和的有理加性字符后，所有乘积字符仍为非主字符。由[调制加权的字符均方](S-FOUR-PRIME-LARGE-DIVISORS.md#对调制也作均方)，再在既约分子上用一次字符 Parseval，对每个 $\nu=\chi,\eta$ 及 $i=0,1$，

$$
\sum_{a\bmod q}^{*}\sum_{|v|\le R}w_v
 |A_{\nu,v}^{(i)}(a/q+\beta)|^2
\ll_f \varphi(q)N(\log(2N))^C .
$$

因 $N|\beta|=o(1)$，额外的短变量平滑因子 $e(-sN\beta u)$ 的光滑范数一致有界。这一步的分子均方用到 Gauss 和平方总和为 $\varphi(q)^2$。与 (4) 相乘，并对整个 $(a,v)$ 求和用 Cauchy–Schwarz，(3) 在 $\mathfrak A_M$ 上的积分贡献绝对值至多为

$$
O_{f,\psi,\varepsilon}\left(
 \frac{M}{N}\,N^\varepsilon\frac{P_M^3 B_0^2}{N}\right)
\ll_{f,\psi,\varepsilon}\frac{M}{N}N^{-1/50+\varepsilon}.
\tag{5}
$$

这里积分宽度给出 $B_0/X$，两个长和的乘积给出 $qX B_0^{1+\varepsilon}$，两个短和在分子及调制上给出 $\varphi(q)N(\log(2N))^C$，再用 $\sum_{q\le P_M}\varphi(q)q\ll P_M^3$。最高阶 $M=N/2$ 时，$P_M=\lfloor N^{8/25}\rfloor$。对其他高阶层级取相应的 $P_M$，$\sum M/N$ 有界，故所有这些主弧的带符号贡献加总后仍有同一幂节省。Taylor 余项每层为 $O_\varepsilon(N^\varepsilon/K)$，加总也有幂节省。

尚待证明的是 (3) 在 $\mathbb T\setminus\mathfrak A_M$ 上的积分加总趋零。这个范围包含分母更大、离开窄主弧以及低层级二进导子不足以覆盖的有理频率。高导子投影已经把 (5) 直接用于奇偶差；最高阶和总的加权趋零仍未闭合。以上推导尚未形式化为 Lean。

对弧偏移取均方可扩大这段主弧。对于余下的弧，也可在 Fourier 展开中剔除短变量或长变量重合的项。[扩宽高导子弧与去掉弧外对角项](S-FOUR-PRIME-ARC-MEAN.md)
