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

## 公因子较大时的 Type I–II 块

继续在 Dirichlet GRH 下工作，保持 $U=V=\lfloor N^{1/50}\rfloor$。记短变量上的两个分量为

$$
I(m)=(A*\log-A*\mathbf1*C)(m),\qquad
II(m)=((\mu-A)*\mathbf1*(\Lambda-C))(m).
$$

在 $m\asymp N$ 上有 $\Lambda(m)=I(m)+II(m)$。令 $x=n+sm=td$、$x'=n+sm'=ue$ 和 $g=(d,e)$。保持原来的 $d,e>D$、$L<[d,e]\le2L$、$J<|m-m'|\le2J$ 及调制核。可以对 $g,t,u$ 分别限定任意区间，以下用到的界是 $g\ge G_0\ge1$、$t\le T_0$ 和 $u\ge U_0\ge1$。记保留 $I(m)II(m')$ 的归一化带符号块为 $\Delta^{I,II}_{M,L,J}$，即在固定 $n=Mh$ 的除数和中用 $I(m)II(m')$，再乘 $M(-1)^h\psi(h/Y)/(N^3\mathfrak S(N)^2)$ 并对 $h$ 求和。若从两侧真实素数权开始，可先换回奇数上的 $\Lambda$。素数幂误差在该块上至多为 $O_\varepsilon(KN^{-1/2+\varepsilon})$，因为每侧的真素数幂只有 $O(\sqrt N(\log N)^C)$ 个，且固定短整数后长除数重数为 $O_\varepsilon(N^\varepsilon)$。

在这些截断下，有一致估计

$$
\boxed{
|\Delta^{I,II}_{M,L,J}|
\ll_{f,\psi,\varepsilon}
N^\varepsilon\,\frac{KUV\sqrt X}{N}
\min\left\{\sqrt{\frac{T_0}{G_0}},\,
\frac{X}{G_0\sqrt{L U_0}}\right\}.
}
\tag{5}
$$

**内层估计。** 固定 $n,m',e$ 后，$u=x'/e$ 固定，可先检查它所在的区间。将 $I(m)$ 展开为至多 $O(UV)$ 个 $q\mid m$ 的项，系数和可分到光滑权中的 $\log(m/q)$ 至多为对数次幂。固定 $t$ 和 $g\mid e$，写 $d=gk$，保留 $(k,2e)=1$。限制 $q\mid m$ 变为 $tgk\equiv n\pmod q$。令 $q_1=q/(q,tg)$，在相容时得到一个 $k$ 模 $q_1$ 的类。设 $c$ 为该类与 $q_1$ 的最大公因子。若 $(c,2e)>1$ 或 $\mu(c)=0$，该类无贡献。其余类写成 $k=cj$，在 $j$ 的既约类上展开字符，并用主字符保留 $(j,2ec)=1$。于是 $\mu(d)=\mu(g)\mu(c)\mu(j)$。将硬间距、长除数范围和 $L<ek\le2L$ 与调制核合并，仍得到前面式 (2) 所用的离散 Fourier 系数界 $\ll\log(2N)/(1+|\ell|)$。对硬间距，固定 $m'$ 后至多需要两个区间。

在式 (2) 中，短坐标是 $s(tgcj-n)/N$，Mellin 中心是 $n/(tgc)$。取 $\ell$ 上的加权 Cauchy–Schwarz，故固定这组参数的内和为

$$
\ll_{f,\varepsilon}N^\varepsilon\sqrt{\frac{X}{tgc}}
\le O_{f,\varepsilon}\!\left(N^\varepsilon\sqrt{\frac{X}{tg}}\right).
$$

这里保留了 $g^{-1/2}$。式 (2) 的模数和调制一致性适用于这一范围，理由是所有模数和有贡献的 $tgc$ 都至多为 $N$ 的固定次幂，且 $\log d=\log((n+sm)/t)$ 在短坐标中的导数一致受控。若有整数落点，则 Mellin 中心 $\gg1$。由 $u\ge U_0$ 和 $[d,e]>L$，

$$
tug[d,e]=xx'\ll_f X^2
\quad\Longrightarrow\quad
t\ll_f\frac{X^2}{L gU_0}.
$$

于是对 $t$ 先求和，用 $\sum_{t\le B}t^{-1/2}\ll\sqrt B$，再对 $g\mid e$ 求和。由于 $g\ge G_0$，每个 $g$ 给出的界至多为

$$
N^\varepsilon\sqrt X
\min\left\{\sqrt{\frac{T_0}{G_0}},\,
\frac{X}{G_0\sqrt{L U_0}}\right\}.
$$

**外层估计。** $II(m')$ 的绝对值至多为 $O_\varepsilon(N^\varepsilon)$，由三因子除数重数和 von Mangoldt 权上界得到。固定 $n$ 后，$m'\ll N$，每个 $m'$ 的 $e$ 只能取 $x'$ 的除数，故外层带 $\log e$ 的绝对质量至多为 $O_\varepsilon(N^{1+\varepsilon})$。计入 $O(UV)$ 个 Type I 项、$N^{-2}\mathfrak S(N)^{-2}$ 和 $(M/N)\sum_h|\psi(h/Y)|\ll_\psi K$，得到 (5)。整个内外层估计均在固定 $n$ 下完成，故保留真实的 $(-1)^h$ 采样权。它允许任意一致有界的采样权，也适用于其他高阶层级。交换两侧后得到 $II(m)I(m')$ 的对应估计。

式 (5) 先估计完整的同落点块。若沿用此前对[大二进因子](S-FOUR-PRIME-ARC-MISMATCH.md#匹配项中可剔除的短素数间距)和[完整长变量公因子](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#剩余的相关)的删除，删去的部分对各 Vaughan 分量也有幂节省。两处都是整数配对的绝对计数，用 $|I(m)|+|II(m)|\ll_\varepsilon N^\varepsilon$ 即可。

## 新覆盖的最高阶范围

式 (5) 的第一个上界在 $T_0=N^\tau$、$G_0=N^\gamma$ 时给出

$$
|\Delta^{I,II}_{M,L,J}|\ll_\varepsilon
N^{-4/25+(\tau-\gamma)/2+\varepsilon}.
\tag{6}
$$

例如取最高阶 $M=N/2$，固定主距离块 $N/1000<|m-m'|\le2N/1000$，并保留

$$
t,u\asymp N^{9/25},\qquad g\asymp N^{2/25}.
$$

此时 $d,e\asymp N^{21/25}$，故合并模数落在 $[d,e]\asymp N^{8/5}$ 的块。可以取覆盖这一范围的有限个二进合并模数块。两种混合方向均由 (6) 得到 $O_\varepsilon(N^{-1/50+\varepsilon})$。原式 (3) 对 $t,u\asymp N^{9/25}$ 只给出 $O_\varepsilon(N^{1/50+\varepsilon})$，而原式 (4) 控制的是 $I(m)I(m')$。因此在这个参数块，Vaughan 展开后只剩 $II(m)II(m')$。这里的幂节省来自公因子在 Möbius 均方中的增益。

更一般地，在按 $t,g$ 分块后，对任意固定 $\delta>0$，Type I 所在一侧满足 $T_0/G_0\le N^{8/25-2\delta}$ 即有 $O_\varepsilon(N^{-\delta+\varepsilon})$。利用 (5) 的第二个上界，在 $L U_0G_0^2\ge N^{52/25+2\delta}$ 时也有同样的界。这两个范围的估计对 $M$ 和间距块一致，可在对数多个分块和 $2M>N^{9/50}$ 的层级上加总。

其余混合项仍需在两条条件均失去固定幂裕量的块上估计。例如在 $g\asymp1$ 且 Type I 一侧的互补因子超过 $N^{8/25}$ 时，(6) 本身不再节省。完整最高阶和及所有高阶层级的加权趋零尚未闭合。以上是 Dirichlet GRH 下的经典推导，尚未形式化为 Lean。

在同一个最高阶块内，还可以剔除短因子乘积较小、或模数对数量较少的一部分纯 Type II–II。余下的大乘积块保留真实的 CRT 奇偶落点。[Type II–II 的因子范围](S-FOUR-PRIME-TYPE-II.md)
