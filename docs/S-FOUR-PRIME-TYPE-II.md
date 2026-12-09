# 同落点 Type II–II 的因子范围

沿用[大合并模数中 Type I–II 的估计](S-FOUR-PRIME-LCM-PRIME-FACTORS.md#公因子较大时的-type-iii-块)的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$、$f,\psi$ 和调制权。用 $n=Mh$、$Y=X/M$、$s=\pm1$，并令

$$
n+sm=td,\qquad n+sm'=ue,\qquad g=(d,e).
$$

保留 $d,e>D$、$L<[d,e]\le2L$ 和 $J<|m-m'|\le2J$。从真实短素数权换回 von Mangoldt 权时，可以始终保留 $(mm',M)=1$。原短素数都满足该条件，素数幂的替换误差仍是 $O_\varepsilon(KN^{-1/2+\varepsilon})$。此后 Vaughan 展开在奇数上作，所有分量都继承这条互素限制。以下给出 Dirichlet GRH 下可加总的 Type II–II 子块，并写出余下相关的采样公式。

## 两侧同时按短因子乘积分块

令 $U=V=\lfloor N^{1/50}\rfloor$，写

$$
W(m)=\sum_{\substack{abc=m\\a>U,\ b>V}}\mu(a)\Lambda(b).
$$

在任一 $a,b$ 的独立截断上，将这一侧写成 $\sum_{q\mid m}\alpha(q)$，其中 $q=ab$，$\alpha(q)$ 是对 $a b=q$ 的系数和，满足 $|\alpha(q)|\ll_\varepsilon N^\varepsilon$。右侧用 $q'=a'b'$。可以限制两个模数都在指定的二进区间，也可以指定允许的模数对集合 $\mathcal C$。只要这集合固定了 $n,g,t,u$ 后与两个长 Möbius 求和变量无关，就可用其一致的基数上界 $P$。下述估计也允许每个整除项带有限个短坐标光滑权，如 $\log(m/N)$，系数和光滑范数至多损失对数。

设 $t\asymp T_1$、$u\asymp T_2$、$g\asymp G$，记这块的归一化带符号和为 $\Delta(\mathcal C)$。在 Dirichlet GRH 下有

$$
|\Delta(\mathcal C)|\ll_{f,\psi,\varepsilon}
N^\varepsilon\frac{K X}{N^2}\sqrt{T_1T_2}\,P
\ll_{f,\psi,\varepsilon}
N^\varepsilon\frac{K^3 P}{\sqrt{G L}}.
\tag{1}
$$

**固定落点的估计。** 把 $d=g r,e=g r'$ 写成 $(r,r')=1$、$(rr',g)=1$ 的形式，再用 $\sum_{k\mid(r,r')}\mu(k)$ 分离互素条件。代入 $r=k z,r'=k z'$ 后，平方自由条件保留 $(zz',gk)=1$，长 Möbius 权成为外系数乘 $\mu(z)\mu(z')$。因 $n\equiv0\pmod M$，短整数的互素条件还等价于保留 $t,u,g,k,z,z'$ 与 $M$ 互素，可以由外层条件与主字符实现。

固定 $t,u,g,k,q,q'$，整除条件化成 $tgkz\equiv n\bmod q$ 及 $ugkz'\equiv n\bmod q'$。如[小因子估计](S-FOUR-PRIME-LCM-PRIME-FACTORS.md#在保留分块时估计-möbius-和)所做，先除去共同因子，再展开剩余的既约类。若分解剩余类时还需提出因子 $c_0$ 或 $c'_0$，Mellin 中心分别为 $n/(tgkc_0)$ 和 $n/(ugkc'_0)$。字符系数的绝对值和至多为 $1$。长除数截断与 $L<gk^2zz'\le2L$ 可按[两侧小因子估计](S-FOUR-PRIME-LCM-PRIME-FACTORS.md#两侧同时取小因子时)用半整数截点的 Perron 积分分离。积分高度取充分大的固定次幂，误差可吸收为任意幂小。提出因子后，只在各变量上加入实部非负、虚部为多项式大小的 Mellin 幂。

硬间距与调制核的离散 Fourier 系数为 $O(\log(2N)/(1+|\ell|))$。故用[移动窗调制 Möbius 均方](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#移动窗里的调制-möbius-均方)分别控制两侧，再对 $\ell$ 用 Cauchy–Schwarz，可以把固定参数的和界为

$$
O_\varepsilon\left(N^\varepsilon
\sqrt{\frac{X}{tgkc_0}\frac{X}{ugkc'_0}}\right)
\ll_\varepsilon N^\varepsilon\frac{X}{gk\sqrt{tu}} .
$$

这里所需的模数和积分高度都是 $N$ 的固定次幂。该均方估计对所加入的 Perron 幂仍一致，理由是分母变为 $L$ 函数在同一右半平面上的纵向平移。选择字符展开模数时，可以额外乘上 $\operatorname{rad}(2M)$ 以保留上述互素条件。

**加总。** 对 $k$ 和二进范围内的 $g$ 使用 $\sum k^{-1}\ll\log(2N)$ 和 $\sum_{g\asymp G}g^{-1}\ll1$。对 $t,u$ 求和带来 $O(\sqrt{T_1T_2})$。固定 $n$ 时，至多有 $P$ 个模数对。再除以 $N^2\mathfrak S(N)^2$，乘 $M(-1)^h\psi(h/Y)/N$，并对 $h$ 求和，得到 (1) 的第一个界。第二个界来自非空块上的关系

$$
tu\,g[d,e]=(n+sm)(n+sm')\asymp X^2,
\qquad T_1T_2 G L\asymp X^2 .
$$

整个估计在固定 $n$ 下进行，保留原采样符号 $(-1)^h$。若继续删除[大二进因子](S-FOUR-PRIME-ARC-MISMATCH.md#匹配项中可剔除的短素数间距)和[过大的完整长变量公因子](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#剩余的相关)，可直接用原来的绝对计数。限制模数对后，固定 $(m,m')$ 的系数总绝对值仍可由除数重数的 $N^\varepsilon$ 界吸收。

## 最高阶示例及可加总范围

继续用上一步已经排除两个 I–II 方向的块

$$
M=N/2,\qquad T_1,T_2\asymp N^{9/25},\quad
G\asymp N^{2/25},\quad L\asymp N^{8/5},
\qquad N/1000<J'\le2N/1000,\quad J'=|m-m'|.
$$

式 (1) 在该块化为 $|\Delta(\mathcal C)|\ll_\varepsilon N^{-6/25+\varepsilon}P$。两个具体的 Type II–II 子块如下。

- 若 $q,q'\asymp N^{11/100}$，则 $P\ll N^{22/100}$，得到 $O_\varepsilon(N^{-1/50+\varepsilon})$。例如四个带权短因子 $a,b,a',b'$ 都可取在 $N^{11/200}$ 附近，远大于 $U,V$。
- 若 $q,q'\asymp N^{7/50}$ 且 $(q,q')\ge N^{3/50}$，则 $P\ll N^{11/50}$，同样得到 $O_\varepsilon(N^{-1/50+\varepsilon})$。这里按共同因子 $r$ 求和，模数对数至多为 $\sum_{r\ge H}\lfloor 2Q/r\rfloor\lfloor 2Q'/r\rfloor\ll QQ'/H$。

还可对单个落点使用模数计数。例如在 $(q,h)\ge H$ 的部分，$q\asymp Q$ 的模数至多有 $O_\varepsilon(N^\varepsilon Q/H)$ 个，按 $h$ 的因子求和即可。这个计数界对 $h$ 一致，可直接用于 (1)。它也控制了 $(q,gt)$ 很大的块，因为 $q\mid m$ 与 $gt\mid n+sm$ 强制 $(q,gt)\mid Mh$，而这里 $(q,M)=1$。

还有一个单侧界。若已把一侧写成至多 $O(Q)$ 个模数，且另一侧任意 Type II 分量逐点至多为 $N^\varepsilon$，则[单侧估计](S-FOUR-PRIME-LCM-PRIME-FACTORS.md#公因子较大时的-type-iii-块)的证明给出

$$
|\Delta|\ll_\varepsilon N^\varepsilon
\frac{K\sqrt X}{N}\sqrt{\frac{T_1}{G}}\,Q
\ll_\varepsilon N^{-3/50+\varepsilon}Q
\tag{2}
$$

最后一个界用的是本节最高阶示例的参数。例如 $Q\le N^{1/20}$ 时，另一侧可保留全部 Type II，并取得 $O_\varepsilon(N^{-1/100+\varepsilon})$。任给固定 $\delta>0$，在 $P\le N^{6/25-\delta}$，或任一侧的 $Q\le N^{3/50-\delta}$ 的块上，估计为 $O_\varepsilon(N^{-\delta+\varepsilon})$。界对 $M$ 和间距块一致。同一固定幂节省可在对数多个因子块、间距块和高层级上加总。

## 对单个短因子截断后先做卷积

可以先合并一侧的未截断因子，再决定它需要多少模数。对 $a$ 的小段，精确恒等式为

$$
W_{a\le A_0}(m)=
\sum_{\substack{U<a\le A_0\\a\mid m}}\mu(a)
\left[\log(m/a)-\sum_{\substack{b\le V\\ b\mid m/a}}\Lambda(b)\right].
\tag{3}
$$

由 $\sum_{b\mid r}\Lambda(b)=\log r$，右侧只需要模数 $q\le A_0V$。对 $b$ 的小段，若 $B_0$ 低于短整数支持的下端，则 $m/b>1$，故 $\sum_{a\mid m/b}\mu(a)=0$，给出

$$
W_{b\le B_0}(m)=
-\sum_{\substack{V<b\le B_0\\b\mid m}}\Lambda(b)
\sum_{\substack{a\le U\\ab\mid m}}\mu(a).
\tag{4}
$$

这里只需要模数 $q\le U B_0$。式 (3)、(4) 分别包含这一侧整段未截断的另一变量。例如，两侧各自限制 $a$ 或 $b$ 中的一个因子不超过 $N^{9/100}$，对相应整体作卷积后，$P\ll N^{22/100}$，故仍有 $N^{-1/50+\varepsilon}$ 的节省。这一结论覆盖其中原本有 $ab\gg N^{11/100}$ 的三因子项，节省来自把整段系数先相加。

还可同时提高两个 Vaughan 截断。记 $W_{U,V}=(\mu\mathbf1_{>U})*\mathbf1*(\Lambda\mathbf1_{>V})$，令 $I_{U,V}$ 为对应的 Type I 分量。在短窗口支撑上，

$$
W_{U,V}-W_{A_0,B_0}=I_{A_0,B_0}-I_{U,V}.
\tag{5}
$$

右端是模数不超过 $A_0B_0$ 的组合。把两侧分别换成 $W_{A_0,B_0}$，两次替换的误差都可用 (2) 控制。例如 $A_0=B_0=\lfloor N^{1/40}\rfloor$ 时，替换造成的总误差为 $O_\varepsilon(N^{-1/100+\varepsilon})$。因此后续可同时保留 $a,a',b,b'>N^{1/40}$ 的范围。更一般地，取 $A_0=N^\alpha,B_0=N^\beta$，只需 $\alpha,\beta\ge1/50$ 且 $\alpha+\beta<3/50$，即可保住固定幂节省。

若 $\Lambda(b)$ 中的 $b$ 是指数至少为二的素数幂，并且 $b\ge B_*$，则 $\sum_b b^{-1}\ll_\varepsilon B_*^{-1/2}N^\varepsilon$。在这一侧先按 $b\mid m$ 数整数，固定 $m$ 后其余因子和长除数的重数至多为 $N^\varepsilon$，另一侧的绝对质量至多为 $N^{1+\varepsilon}$。因此该部分还有直接界 $O_\varepsilon(K B_*^{-1/2}N^\varepsilon)$，可无条件剔除 $B_*\ge N^{2/5+2\delta}$ 的真素数幂段。

## 剩余的奇偶相关

在上一块已经取 $A_0=B_0=N^{1/40}$ 的写法中，仍可按 $q,q'$ 及其公因子分块，并用 (1)、(2) 删除满足各自幂节省条件的部分。剩余块可消去 $h$ 求和的形式变量。给定 $g,t,u,m=abc,m'=a'b'c'$，由 $(mm',M)=1$ 得 $gt,gu$ 与 $M$ 互素。两条件为

$$
h\equiv-s\overline M m\pmod{gt},\qquad
h\equiv-s\overline M m'\pmod{gu}.
$$

它们相容当且仅当 $m\equiv m'\pmod{g(t,u)}$。相容时置 $P_0=g[t,u]$，取唯一的 $h_0\in[0,P_0)$。在该块 $P_0\ge g\max(t,u)\asymp N^{11/25}\gg K$，因此 $\psi$ 支撑内的奇偶核精确为 $(-1)^{h_0}\psi(h_0/Y)$。在这一个落点上取

$$
d=(Mh_0+sm)/t,\qquad e=(Mh_0+sm')/u,
$$

并重新检查 $(d,e)=g$ 及 $L<[d,e]\le2L$。原权在所有这些条件下仍为 $\mu(a)\mu(a')\Lambda(b)\Lambda(b')\mu(d)\mu(e)\log d\log e$ 乘短窗和调制核。这个公式同时保留短变量和长变量的 Möbius 符号。

例如 $a,b,a',b'\asymp N^{1/3}$ 时，$q,q'\asymp N^{2/3}$，$c,c'\asymp N^{1/3}$。固定 $h,g,t,a,b$ 后，若 $(ab,gt)=1$，则 $c$ 被指定在模 $gt\asymp N^{11/25}$ 的一个类内。短窗只给 $O(N^{1/3})$ 的 $c$ 区间，至多留下一个落点。在这个区间，(1) 的一般模数对计数和 (2) 的单侧计数都无法给出幂节省。

## 剔除 CRT 奇偶核中的小既约分母

设 $\mathrm e(x)=\exp(2\pi i x)$，$\widehat\psi(\xi)=\int\psi(x)\mathrm e(-\xi x)\,dx$。对模 $P_0$ 的任意整数代表 $r_0$，直接把 $x\mapsto\psi(x/Y)\mathrm e(x/2)$ 周期化，得到

$$
\begin{aligned}
H_{P_0}(r_0)
&=\sum_{h\equiv r_0\bmod P_0}(-1)^h\psi(h/Y)\\
&=\frac{Y}{P_0}\sum_{\nu\in\mathbb Z}
\widehat\psi\!\left(Y\big(\nu/P_0-1/2\big)\right)
\mathrm e(\nu r_0/P_0).
\end{aligned}
\tag{6}
$$

这给出精确的奇偶投影。对任意固定 $\xi_0>0$，因 $\psi$ 光滑紧支撑，截去 $|\nu-P_0/2|>(P_0/Y)N^{\xi_0}$ 只产生任意幂小的系数绝对和。

令 $b_0=g(t,u)$、$t_0=t/(t,u)$、$u_0=u/(t,u)$，则 $P_0=b_0t_0u_0$ 且 $(t_0,u_0)=1$。在相容类写 $m=r+b_0z$、$m'=r+b_0z'$。由 CRT，式 (6) 在 $r_0=h_0$ 上的相位精确分解为

$$
\mathrm e(-s\nu\overline M r/P_0)\,
\mathrm e(-s\nu\overline M\,\overline{u_0}z/t_0)\,
\mathrm e(-s\nu\overline M\,\overline{t_0}z'/u_0).
\tag{7}
$$

其中 $\overline M$ 取模 $P_0$ 的逆，$\overline{u_0}$、$\overline{t_0}$ 分别取模 $t_0,u_0$ 的逆。因此两侧既约分母为 $t_0/(\nu,t_0)$ 和 $u_0/(\nu,u_0)$。

当一侧分母不超过 $Z_0$ 时，例如 $t_0/(\nu,t_0)\le Z_0$，有 $t_0/d\mid\nu$，其中 $d\mid t_0$ 且 $d\le Z_0$。在这个频率进程中，$\widehat\psi$ 的自变量间距为 $Yt_0/(P_0d)$。用 Schwartz 衰减求和并乘回 $Y/P_0$，每个 $d$ 给出的系数绝对和为 $O_\psi(Y/P_0+d/t_0)$。对两侧和各自的除数求和，小分母部分的系数绝对和至多为

$$
O_{\psi,\varepsilon}\left(
N^\varepsilon\left(\frac{Y}{P_0}+\frac{Z_0}{t_0}+\frac{Z_0}{u_0}\right)\right).
\tag{8}
$$

按[原来的长变量公因子估计](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#剩余的相关)，可以先剔除 $(n+sm,n+sm')>KN^\eta$ 的部分，误差为 $O_\varepsilon(N^{-\eta+\varepsilon})$。固定绝对计数时仍可应用到 Vaughan 权，因为其逐点大小至多为 $N^\varepsilon$。余下有 $g(t,u)\le KN^\eta$。在本节示例中，$P_0\gg N^{11/25}$，$t_0,u_0\gg N^{6/25-\eta}$。取 $\eta=1/100$、$Z_0=N^{1/50}$，则 (8) 为 $O_\varepsilon(N^{-21/100+\varepsilon})$。

乘回算术权时，可以在整个式 (6) 中保留原来对 $t,u,g,[d,e]$ 的限制。即使暂去 $\psi$，$(Mh_0+sm)(Mh_0+sm')=tu\,g[d,e]\asymp X^2$ 仍强制 $Mh_0\asymp X$，所以只有 $O(Y)$ 个可行 $h_0$。逐落点数短整数和长除数，去掉 (6) 后的归一化绝对质量为 $O_\varepsilon((M/N)Y N^\varepsilon)=O_\varepsilon(KN^\varepsilon)$。故两侧任一既约分母至多 $N^{1/50}$ 的频率总贡献为 $O_\varepsilon(N^{-1/100+\varepsilon})$。同一个固定指数包括 $M\ge N^{97/100}$ 的层级，因为仍有 $Y\ll P_0$，且 $KY/P_0\ll N^{24/25}/M\le N^{-1/100}$。

余下需要控制两侧既约分母都大、同时带有 $\mu(d)\mu(e)$ 的式 (7) 相关。长除数由共同的 $h_0$ 决定，外层相位虽已分离，长 Möbius 权仍耦合两个短变量。最高阶若要再得幂节省，须把相应未归一化的和控制到 $O_\varepsilon(N^{2-\delta+\varepsilon})$。上述范围约化和幂节省尚未形式化为 Lean，余下的大乘积 Type II–II 尚未闭合。

在六个短因子均衡的最高阶块，按 $(t,u)$ 联合计数可把单侧可剔除的分母扩到 $N^{23/100}$。保持 $d,e$ 的奇偶配对还把余下估计写成短权的平移差。[最高阶平衡块的 CRT 联合平均](S-FOUR-PRIME-BALANCED-CRT.md)
