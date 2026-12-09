# 大合并模数块中的短素数因子

沿用[合并模数和短素数间距分块](S-FOUR-PRIME-LCM-GAP-BLOCKS.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$、$f$ 和 $\psi$。在 Dirichlet GRH 下，若一侧长除数的互补因子不超过 $N^{3/10}$，可以在每个合并模数与短素数间距块内剔除该侧短素数权的 Vaughan 小因子项。误差界可直接用于带符号的加总。

## Vaughan 分解和互补因子

记 $n=Mh$、$Y=X/M$，$s=\pm1$。保留 $d,e>D$、$L<[d,e]\le2L$、$J<|m-p'|\le2J$，也可保留 $(d,e)\le G$。先将第一侧的真素数权换成奇数上的 $\Lambda(m)$。真素数幂的总权重为 $O(\sqrt N(\log(2N))^C)$，用两个长变量的除数重数界，这一步在一个归一化的带符号块内为 $O_\varepsilon(KN^{-1/2+\varepsilon})$。取

$$
U=V=\lfloor N^{1/50}\rfloor,\qquad T=\lfloor N^{3/10}\rfloor,
\qquad A=\mu\mathbf1_{[1,U]},\quad C=\Lambda\mathbf1_{[1,V]} .
$$

Vaughan 恒等式为

$$
\Lambda=A*\log+C-A*\mathbf1*C+(\mu-A)*\mathbf1*(\Lambda-C).
\tag{1}
$$

在短变量支撑 $m\asymp N$ 上，$C(m)=0$。在 $t=(n+sm)/d\le T$ 的部分，下面估计 $A*\log$ 和 $A*\mathbf1*C$。这两项分别展开为 $q\mid m$ 的权重，其中 $q=a$ 或 $q=ab$，$a\le U,b\le V$。第一种的内部权为 $\log(m/q)$，第二种的内部权为 1，外部系数包含 $\Lambda(b)$，故两种都可按至多 $UV$ 项及对数权计。

## 在保留分块时估计 Möbius 和

固定 $n,p',e,t,q$，并按 $g=(d,e)$ 写 $d=gk$。$\mu(d)$ 只在平方自由数上有质量，所以 $\mu(d)=\mu(g)\mu(k)$，并保留 $(k,e)=1$。因 $m$ 为奇数，$t,g,k$ 也为奇数。条件 $q\mid m$ 变成 $tgk\equiv n\pmod q$。令 $q_1=q/(q,tg)$；在相容时，这是 $k$ 的一个模 $q_1$ 的剩余类。若这个类与 $q_1$ 的公因子为 $c$，则写 $k=cj$，再对 $j$ 的既约类展开字符。条件 $(k,2e)=1$ 和 $\mu(k)=\mu(c)\mu(j)$ 通过诱导到模 $2e c q_1$ 的字符实现。若 $c$ 不满足相应的互素和平方自由条件，该类的贡献为零。展开系数的绝对和为 1。

此时

$$
m=s(tgcj-n),\qquad [d,e]=e k .
$$

$d$ 的上下限、$L<[d,e]\le2L$ 和硬间距条件共同把 $m$ 限制到至多两个区间。固定 $p'$ 后，将这些区间的指示函数乘以 $\sum_{|v|\le R}w_v e(v(m-p')/N)$，在模 $N$ 的整数剩余类上展开。其 Fourier 系数 $c_\ell$ 满足

$$
|c_\ell|\ll \frac{\log(2N)}{1+|\ell|}\qquad(|\ell|\le N/2).
$$

这是[硬间距展开](S-FOUR-PRIME-LCM-GAP-BLOCKS.md#合并模数不超过-n-除以对数幂时的加权界)的同一个几何级数及卷积界，适用于任意两个区间。区间均可截到 $f$ 的支撑所在的 $[0,N/2)$，所以真整数点上的展开是精确的。

对每个展开后的乘法字符 $\xi$，令 $y_0=n/(tgc)$、$u(j)=s(tgcj-n)/N$。由[移动窗中的调制 Möbius 均方](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#移动窗里的调制-möbius-均方)，

$$
\sum_{|\ell|\le N/2}\frac{1}{1+|\ell|}
\left|\sum_j\mu(j)\xi(j)b(u(j))e(\ell u(j))\right|^2
\ll_{f,\varepsilon}N^\varepsilon y_0 .
\tag{2}
$$

这里 $b(u)$ 包含 $f(u)$、$\log((n+sNu)/t)$，并可包含 $\log(Nu/q)$。这些权的光滑范数至多为对数次幂。调制上限扩到 $N/2$，字符模数和 Mellin 高度仍为多项式大小，同一个证明适用。在保留的大公因子上限内 $y_0$ 至少有一个正幂下界；若去掉这个上限，也可直接略去窗口内没有整数 $j$ 的情形，其余有 $y_0\gg1$。GRH 的倒数 $L$ 函数界也适用于主字符，所以这一步不需要另减主项。

对 $\ell$ 用 (2) 和 Cauchy–Schwarz，内部和的绝对值至多为 $O_\varepsilon(N^\varepsilon\sqrt{X/(tgc)})$。把 $c$ 降到 1 只会放大上界，再对 $g\mid e$ 求和，只损失除数函数的任意小幂。

## 加权带符号块的误差

对 $t\le T$ 的和用 $\sum_{t\le T}t^{-1/2}\ll\sqrt T$。两种小因子项合计，固定 $n,e,p'$ 后的内层绝对值上界为

$$
O_{f,\varepsilon}(N^\varepsilon UV\sqrt{XT}).
$$

外层 $p',e$ 的权重绝对和至多为 $O_\varepsilon(N^{1+\varepsilon})$，由 $e\mid n+sp'$ 的除数重数得到。另一侧已经换成 (1) 的末项时，同样成立，因为该卷积在每个短整数上的绝对值至多为 $N^\varepsilon$。除以 $N^2\mathfrak S(N)^2$ 后再作采样，因 $(M/N)\sum_h\psi(Mh/X)\ll K$，得到

$$
O_{f,\psi,\varepsilon}\left(N^\varepsilon\,\frac{KUV\sqrt{XT}}{N}\right)
=O_{f,\psi,\varepsilon}(N^{-1/100+\varepsilon}).
\tag{3}
$$

这个估计允许在 $h$ 上乘 $(-1)^h$，适用于最高阶和所有采样层级，并且保留原来的合并模数及间距块。对数多个块和层级可直接加总。较一般地，只要 $U=N^\alpha,V=N^\beta,T=N^\tau$ 满足 $\alpha+\beta+\tau/2<1/5$，同一个估计有幂节省。

因此在 $t\le T$ 的一侧可保留 (1) 的末项，把短素数权写成

$$
\sum_{\substack{abc=m\\a>U,\ b>V}}\mu(a)\Lambda(b).
$$

另外，对两个长变量 $x=n+sm$、$x'=n+sm'$，若记对应的互补因子为 $t,u$，则 $tu=xx'/(de)\le C_f^2X^2/[d,e]$。所以在 $[d,e]\ge C_f^2X^2/T\asymp N^{21/10}$ 的块中，$t,u$ 均不超过 $T$，两侧都可作这项替换。对于[双同余类误差](S-FOUR-PRIME-LCM-GAP-BLOCKS.md#在截断块内中心化短素数)，可先加回该处已经有幂节省的主项和混合项，再作本节替换。

## 两侧同时取小因子时

若只要求消去两侧同时取 Vaughan 小因子的部分，可以允许 $t,u$ 中有一个超过 $T$。在 $L<[d,e]\le2L$ 的块内，直接保留 $tu\le C_f^2X^2/L$。下面在固定 $n$ 上估计，因而仍可保留 $(-1)^h$。

写 $d=g a,e=g b$，其中 $(a,b)=1$、$(ab,g)=1$，并保留 $g$ 的原范围。用 $\mathbf1_{(a,b)=1}=\sum_{k\mid(a,b)}\mu(k)$，写 $a=k a',b=k b'$。由于长变量的两个 Möbius 权只支撑平方自由数，归并后是 $\mu(a')\mu(b')$、绝对值至多为 1 的外系数，以及 $(a'b',gk)=1$ 的条件。合并模数条件在展开前是 $L<gab\le2L$，展开后保留乘积条件 $L<gk^2a'b'\le2L$。对短变量的两个小因子模数 $q,q'$ 分别处理 $q\mid m$、$q'\mid m'$，与前段相同。这给出 $a'=c j$、$b'=c'j'$ 上的乘法字符展开。两个独立硬除数截断成为 $j,j'$ 各自的区间限制，剩下的合并模数截断限制乘积 $jj'$。

这三个硬截断均可用半整数截点的 Perron 公式。积分取在 $1/\log(2N)$ 上，高度取充分大的固定次幂 $N^C$。截断误差可用原系数的多项式上界吸收为任意幂小。Perron 因子在两侧短窗和中只添加 $j^{-z}$、$(j')^{-z'}$，其中 $0\le\Re z,\Re z'\le2/\log(2N)$，虚部至多为 $O(N^C)$。式 (2) 对这些附加因子仍成立：在该证明的 Mellin 积分中把 $1/L(s,\xi)$ 换为 $1/L(s+z,\xi)$，线仍在 $1/2$ 右侧。Dirichlet GRH 的次幂界对所加高度一致。Perron 积分核的绝对积分仅损失对数。

短素数间距与调制核一起用差变量 $m-m'$ 的离散 Fourier 展开。它的系数绝对值仍为 $O(\log(2N)/(1+|\ell|))$。对两个独立的 Möbius 和用 (2) 和 Cauchy–Schwarz，固定 $g,k,t,u,q,q'$ 及小因子时，带 Perron 积分的贡献至多为

$$
O_\varepsilon\left(N^\varepsilon\sqrt{\frac{X}{tgkc}\frac{X}{ugkc'}}\right)
\ll_\varepsilon N^\varepsilon\,\frac{X}{gk\sqrt{tu}} .
$$

对 $g,k$ 加总损失对数，对互补因子使用
$\sum_{tu\le C_f^2X^2/L}(tu)^{-1/2}\ll X\log(2N)/\sqrt L$。两侧小因子重数为 $O((UV)^2)$。归一化并作采样后，两侧同时取小因子的总贡献为

$$
O_{f,\psi,\varepsilon}\!\left(
N^\varepsilon\frac{K^3(UV)^2}{\sqrt L}\right).
\tag{4}
$$

在 $L\ge N^{7/5}$ 的块上，(4) 至多为 $O_\varepsilon(N^{-1/50+\varepsilon})$。它统一适用于最高阶和其他高阶层级。对两个小因子端同时出现的项，(4) 不依赖于任何一侧的互补因子是否单独小于 $T$。

剩余块仍需控制 $td=n+sabc$ 等约束下的长 Möbius 权与短变量双线性权的带符号相关。式 (3) 消去了小互补因子一侧的短素数小因子项，式 (4) 消去了大合并模数块中两侧同时为小因子的项。含至少一个短变量双线性权的其余相关尚未给出加权趋零。以上推导尚未形式化为 Lean。
