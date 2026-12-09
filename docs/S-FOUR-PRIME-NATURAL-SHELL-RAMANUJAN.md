# 自然壳双活动相位的 Ramanujan 投影

沿用[最高阶的自然频率壳](S-FOUR-PRIME-BALANCED-NATURAL-SHELL.md)及其互补因子平滑。设 $M=N/2$、$K\asymp N^{1/5}$、$G=N^{2/25}$、$T=N^{9/25}$、$D=N^{21/25}$、$Q=N^{2/3}$、$C=N^{1/3}$。写 $b=(d,d')$、$d=b d_1$、$d'=b d_2$、$L=[d,d']$。取 $G\ll b\le N^{9/100}$、$(q,q',b)=1$、$|w|\le N^{1/20}$、$|q-q'|>N^{2/5}$，以及固定光滑自然壳 $\Phi(K\nu/L)$。两个短整数是 $x=qc,x'=q'c'$。以下估计均未归一化。长权为 $\mu(d)\mu(d')$ 乘对数及可能的 Perron 权，步长系数为 $\sigma_r\sigma_{r'}$。

## 先按既约分母形成联合落点核

对给定频率令 $A=d_1/(\nu,d_1)$、$B=d_2/(\nu,d_2)$，并记 $c_A(n)=\sum_{a\bmod A,\,(a,A)=1}\mathrm e(an/A)$。两短相位同时活动对应 $A,B>1$。

先只固定 $A\mid d_1$，将 $\nu$ 写为 $d_1(k+a/A)$，其中 $a\bmod A$ 为单位。按 $k$ 对自然壳求 Poisson，再对 $a$ 求和，得到精确式

$$
\frac1L\sum_{\nu:\,d_1/(\nu,d_1)=A}
\Phi(K\nu/L)\mathrm e(\nu(h_0-y)/L)
=\frac1{K d_1}\sum_{h\equiv h_0\bmod d'}
\check\Phi((h-y)/K)c_A(J_1),
\qquad J_1=\frac{M(h+r)+s x}{b}.
\tag{1}
$$

事实上，若 $h=h_0+d'j$，则 $J_1\equiv M d_2j\bmod A$，而 $(M d_2,A)=1$。模 $d'$ 的条件由右侧短整数确定。相容条件保证 $J_1$ 为整数。式 (1) 的 Ramanujan 权在固定 $b,h,r,x,A$ 后与左长除数的其余因子无关。

若同时固定 $A,B$，则 $(A,B)=1$，频率可写为 $\nu=(d_1d_2/(AB))k$，其中 $(k,AB)=1$。在模 $AB$ 上作同样的求和，得

$$
\frac1L\sum_{\substack{\nu:\,d_1/(\nu,d_1)=A\\d_2/(\nu,d_2)=B}}
\Phi(K\nu/L)\mathrm e(\nu(h_0-y)/L)
=\frac1{K d_1d_2}
\sum_{h\equiv h_0\bmod b}\check\Phi((h-y)/K)c_A(J_1)c_B(J_2),
\tag{2}
$$

其中 $J_2=(M(h+r')+s x')/b$。这里 $(h-h_0)/b$ 分别乘单位 $M$ 后与 $J_1,J_2$ 模 $A,B$ 同余。式 (2) 同时保留了两个逆元相位的信息，并把它们转为同一个落点上的两个 Ramanujan 权。两式的 $h$ 都可限制在 $|h|\ll K N^\epsilon$，其余由 $\check\Phi$ 的衰减吸收。

## 两侧中等既约分母的联合估计

在 Dirichlet GRH 下，先取 $1<A,B\le Z=N^{27/100}$。对固定 $b,h,r,A$，短变量的总绝对 Ramanujan 质量满足

$$
\sum_{\substack{q\asymp Q,\ c\asymp C\\ b\mid M(h+r)+s q c}}
|\alpha(q)c_A(J_1)|
\ll_\varepsilon N^\varepsilon Q(C/b+A).
\tag{3}
$$

证明是先固定 $q$，令 $j_0=(q,b)$，兼容时 $c$ 在模 $b/j_0$ 的一个类内。沿这个进程，$J_1$ 的步长为 $\pm q/j_0$。由长 Möbius 权的平方自由支撑，可只考虑 $(A,b)=1$，于是对 $\ell\mid A$，$\ell\mid J_1$ 的数目至多为 $O((C j_0/b)(q,\ell)/\ell+1)$。用 $|c_A(J_1)|\le\sum_{\ell\mid(A,J_1)}\ell$，再用 $\sum_{q\asymp Q}(q,b)(q,A)\ll_\varepsilon QN^\varepsilon$ 即得 (3)。右侧同理。这里全程可以保留与 $30030$ 的互素条件，作绝对估计时只扩大取值范围。

**两个长权的分离。** 固定 $A,B,b,h,y,q,q',c,c',r,r'$。对 (2) 中的 $(d_1,d_2)=1$，先保留 $(d_1,B)=(d_2,A)=1$，再展开 $\sum_{u\mid(d_1/A,d_2/B)}\mu(u)$，写 $d_1=Auv,d_2=Buv'$。在这一步，把 (2) 右侧的可分离表达式延拓到这些长除数，互素指标由展开恢复。平方自由条件与固定的单位限制可由主字符实现。原 Perron 权可保留在各自的长变量中，模数与扭曲高度仍为多项式大小。

低短调制下，令 $F_{d,y}(x)=f(x/N)\mathrm e(wx/N)\chi_T((My+sx)/d)$。把左短窗写成

$$
F_{d,y}(x-s\rho_d(r))
=F_{d,y}(x)+\bigl(F_{d,y}(x-s\rho_d(r))-F_{d,y}(x)\bigr).
\tag{4}
$$

第一项在整个长区间上有一致变差。对第二项，在每个 $k_d(r)$ 固定的区间上，它的上界与变差均为 $O(N^{-11/100})$。这是因为 $\partial_x F_{d,y}\ll N^{-19/20}$，乘上 $|\rho_d(r)|\ll D$，并且 Taylor 积分中的 $t$ 自变量在该区间随 $d$ 单调。[自然壳的一侧估计](S-FOUR-PRIME-BALANCED-NATURAL-SHELL.md#对长-möbius-权和步长同时取节省)使用了同一个变差计算。这样的区间至多有 $O(N^{1/5})$ 个。因此在每个长 Möbius 和上使用 GRH 下的扭曲 Mertens 界后，(4) 付出的总因子至多为 $1+N^{9/100}$。

两侧的 Mertens 长度分别为 $D/(b A u)$ 和 $D/(b B u)$，故乘积至多为 $N^{\varepsilon+18/100}D/(b u\sqrt{AB})$。将 $1/(d_1d_2)\asymp b^2/D^2$ 和 $\sum u^{-1}\ll\log N$ 计入，得到长和界 $O_\varepsilon(N^{\varepsilon+18/100}b/(D\sqrt{AB}))$。固定 $q,q'$ 时远离对角的限制独立于长除数，可以全程保留。

对 $h,y$ 计入 $O_\varepsilon(KN^\varepsilon)$，再用 (3) 对两个短和加总，得到 $b,A,B$ 的贡献至多为

$$
O_\varepsilon\left(
N^\varepsilon\frac{K N^2 N^{18/100}}{D\,b\sqrt{AB}}
(1+bA/C)(1+bB/C)\right).
$$

对 $b$ 用调和和，对 $A,B\le Z$ 使用 $\sum_{A\le Z}A^{-1/2}(1+bA/C)\ll \sqrt Z(1+bZ/C)$。故双活动的这个部分满足

$$
\boxed{\quad
|\mathcal S_{A,B\le Z}|
\ll_\varepsilon N^{77/50+\varepsilon}Z(1+N^{9/100}Z/C)^2
=O_\varepsilon(N^{559/300+\varepsilon}) .
\quad}
\tag{5}
$$

这里 $559/300=47/25-1/60$。两个长 Möbius 权都用于取得节省。步长符号 $\sigma_r\sigma_{r'}$ 在核的外层仍保留，此界对步长取了绝对平均。

两个上限也可独立选取。若 $A\le N^\alpha$、$B\le N^\beta$，(5) 的指数为

$$
\frac{77}{50}+\frac{\alpha+\beta}{2}
+(\alpha-73/300)_++(\beta-73/300)_+ ,
\qquad x_+=\max(x,0).
$$

例如 $A\le N^{1/5}$、$B\le N^{8/25}$ 时得到 $O_\varepsilon(N^{47/25-1/300+\varepsilon})$，覆盖一侧超过 $N^{27/100}$ 的部分。

## 一侧较小、另一侧任意的分母

还可以沿 (1) 控制 $1<A\le N^{1/10}$、右侧分母任意的域。自然壳内这个域的右相位自动活动。如果 $d_2\mid\nu$，最小的正频率比值为 $1/(b A)$，但 $b A\le N^{19/100}\ll K$，与壳支撑矛盾。

将左 $c$ 区间的两个端点平滑到宽度 $H_c=C N^{-7/50}$，故 $H_c\gg b A$。在平滑改变的边界上，(3) 的证明仍适用，只须将 $C$ 改为 $H_c$，且可用 $H_c\gg b A$ 吸收取整误差。固定 $h,d',q,q',c,c',r,r',A$ 后，左长除数为 $d=b A v$。在最近整数区间上用 GRH 的扭曲 Mertens 界，再将 (1) 中的 $1/d_1$ 计入，界为

$$
O_\varepsilon\left(N^{1/5+\varepsilon}\frac bD\sqrt{\frac{D}{b A}}\right).
$$

右侧按 $d'\mid M(h+r')+s x'$ 数短整数。对固定 $d',h,r'$ 有 $O(N/D)$ 个 $x'$，每个分解为 $q'c'$ 的方式只有 $N^\varepsilon$。故短因子平滑误差至多为

$$
O_\varepsilon\left(
N^\varepsilon\,\frac{K N^{2-7/50+1/5}}{\sqrt D\sqrt G}
\sum_{A\le N^{1/10}}A^{-1/2}\right)
=O_\varepsilon(N^{37/20+\varepsilon}).
\tag{6}
$$

**平滑后的左侧进程。** 固定 $q$，令 $j_0=(q,b)$。若进程相容，在模 $b/j_0$ 的一个类里数 $c$，保留单位条件时再乘固定模数。展开 $c_A(J_1)$ 后，其每个既约分子在此进程的相位步进被 $s q/j_0$ 乘上固定单位。因为 $(A,b)=1$，若 $A\nmid q$，该步进距整数至少为 $1/A$。外加的短调制步进至多为 $O(|w|Q b/N)=o(1/A)$。而 $H_c/(bA)\gg N^{1/300}$，故对 $c$ 作 Poisson，所有这些非整数步进的和都为任意幂小。$t$ 窗在 $c$ 坐标上的尺度 $D\Delta T/Q$ 大于 $H_c$，$f$ 的尺度也大于 $H_c$；这给出了所需的统一导数界。

若 $A\mid q$，Ramanujan 权简化为 $c_A(h+r)$，可将左 $c$ 和换成进程密度乘连续积分，误差仍为任意幂小。这个密度至多为 $O(j_0/b)$，相容还要求 $j_0\mid h+r$。对 $q$ 用

$$
\sum_{\substack{q\asymp Q\\ A\mid q}}(q,b)\ll_\varepsilon N^\varepsilon Q/A
$$

（因 $(A,b)=1$），对 $h$ 用 $\sum_{|h|\ll KN^\epsilon}|c_A(h+r)|\ll_\varepsilon KN^\varepsilon$，后者来自 Ramanujan 的除数展开及 $A\ll K$。左积分用 (4) 分成基准项与平移误差。基准项的长和只用一个区间；误差项的长和乘上 $N^{1/5-11/100}=N^{9/100}$。右侧仍保留长权和步长权，用短整数的绝对计数。于是基准项和误差项分别为

$$
O_\varepsilon\left(N^\varepsilon\frac{K N^2}{\sqrt{D G}}\sum_A A^{-3/2}\right)
=O_\varepsilon(N^{87/50+\varepsilon}),\qquad
O_\varepsilon(N^{183/100+\varepsilon}).
$$

这里 $\sum A^{-3/2}$ 中的一次 $A^{-1}$ 来自 $A\mid q$，一次 $A^{-1/2}$ 来自长 Möbius 和。连同 (6)，一侧较小的整个指定子域至多为 $O_\varepsilon(N^{37/20+\varepsilon})$。交换两侧同样成立。以上各步允许在远离对角的条件下只加总满足筛选的 $q,q'$。

## 剩余区间

两个估计都作用于 $d_1\nmid\nu,d_2\nmid\nu$ 的真实子域。(5) 处理两侧既约分母均不超过 $N^{27/100}$，(6) 处理任一侧不超过 $N^{1/10}$ 的非平凡既约分母。它们使用同一自然壳落点核，保留两个长权和步长差分系数。其中 (5) 分别对两个长 Möbius 和取节省。

在 $A,B>N^{1/10}$ 且离开 (5) 所覆盖的矩形后，随分母增长，短 $c$ 进程在模 $b A$ 或 $b B$ 上的取值变稀，(3) 的端点项开始增大。同时 $d_1/A$ 或 $d_2/B$ 的 Möbius 区间缩短，在对分母求和后两侧独立的 Mertens 估计已无足够的节省。这里仍需对 Ramanujan 权和远离对角的 $q,q'$ 作带符号联合平均。完整双活动自然壳的 $O(N^{47/25-\eta})$ 尚未证出，以上推导尚未形式化为 Lean。
