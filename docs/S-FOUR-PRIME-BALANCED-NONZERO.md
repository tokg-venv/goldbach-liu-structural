# 平衡差分平方和的非零 CRT 频率

沿用[差分侧的同余碰撞](S-FOUR-PRIME-BALANCED-DIFFERENCE.md)的 $M=N/2$、$K\asymp N^{1/5}$、$G=N^{2/25}$、$T=N^{9/25}$、$D_0=N^{21/25}$。短变量写成 $x=qc,x'=q'c'$，其中 $q=ab,q'=a'b'\asymp N^{2/3}$，$c,c'\asymp N^{1/3}$。固定 $b_0=(d,d')\le N^{9/100}$，保留 $(q,q',b_0)=1$、$|q-q'|>N^{2/5}$、两侧长 Möbius 权及有符号步长系数 $\sigma_r\sigma_{r'}$。以下估计的是未归一化平方和中的贡献。$\nu$ 表示对采样 $h$ 求 Poisson 后的整数频率，$w$ 仍表示短变量的调制。

## 平滑互补因子边界

在所展开的平方和中，将 $t,t'$ 的硬区间指示替换成过渡宽度 $\Delta T=T N^{-1/4}$ 的光滑截断。对每个 $h,g,r,r'$，若 $t$ 落在边界区间，固定 $t$ 后原短整数 $m$ 在模 $gt$ 的一个类内。步长平移后的短权仍为 $O_\varepsilon(N^\varepsilon)$。另一侧按模 $g$ 数短整数，每个整数的长除数重数可吸收到 $N^\varepsilon$，包括平方和中共同的 $k$。因此这次替换在采样和上造成的误差至多为

$$
O_\varepsilon\left(N^{2+\varepsilon}\frac{K}{G}\frac{\Delta T}{T}\right)
=O_\varepsilon(N^{187/100+\varepsilon}).
$$

零频密度上的替换也满足这个界。两个 $h$ 区间只在长度 $O(D_0\Delta T/M)=O(K N^{-1/4})$ 的边界上改变。由 $(q,q',b_0)=1$，每组 $q,q'$ 的兼容短因子对数为 $O(C^2/b_0)$，其中 $C=N^{1/3}$。乘 $[d,d']^{-1}=b_0/(dd')$ 后加总，即得同样的误差。因此可对采样减密度的原差精确使用平滑 Poisson 展开，代价低于 $N^{47/25}$。

## 分离 Poisson 相位

令 $d=b_0 d_1,d'=b_0 d_2$、$L=[d,d']=b_0d_1d_2$，其中 $(d_1,d_2)=1$，$D_1=D_0/b_0$ 是 $d_1,d_2$ 的共同量级。由原兼容条件，固定 $x$ 的类 $\ell\bmod b_0$ 后，可以写

$$
x=\ell+b_0 z_1,\qquad
x'=\ell+sM(r-r')+b_0 z_2 .
$$

设 $h_0$ 是相容类在模 $L$ 下的代表。用 $\overline M$ 表示模 $L$ 的逆，则

$$
\mathrm e(\nu h_0/L)=
\mathrm e\!\left(-\nu r/L-s\nu\overline M\ell/L\right)
\mathrm e\!\left(-s\nu\overline M\,\overline{d_2} z_1/d_1\right)
\mathrm e\!\left(-s\nu\overline M\,\overline{d_1} z_2/d_2\right).
\tag{1}
$$

这里 $\overline{d_2}$ 取模 $d_1$ 的逆，$\overline{d_1}$ 取模 $d_2$ 的逆。Poisson 的 $\nu$ 项还有 $L^{-1}\int \mathrm e(-\nu y/L)\omega(y/K)\,\cdots\,dy$。积分内的两个互补因子截断分别以 $(My+sm)/d$ 和 $(My+sm')/d'$ 为变量。固定实数 $y$ 后，它们与 $f(m/N)\mathrm e(wm/N)$ 等短窗分别归入两侧，因此仍可按 (1) 分离。

两个涉及 $q,q'$ 的筛选也可分离。$(q,q',b_0)=1$ 用 $\sum_{j\mid(q,q',b_0)}\mu(j)$ 展开，至多增加 $\tau(b_0)$。远离对角的指示 $\mathbf1_{|q-q'|>N^{2/5}}$ 在覆盖 $q-q'$ 取值的循环群上作有限 Fourier 展开。由几何级数，系数绝对和为 $O(\log N)$，每项只是分别在 $q,q'$ 上增加模为 $1$ 的相位。以下估计对所有这些分离参数一致。两个长 Möbius 权与 $\sigma_r\sigma_{r'}$ 始终在原展开中保留。

## 每个非零频率的联合平均

固定 $b_0,\ell,r,r',y$ 及上述分离参数。对左侧，在固定 $d_1$ 后把短和记为

$$
U_{d_1}(a)=\sum_{z_1}u_{d_1}(z_1)\mathrm e(a z_1/d_1).
$$

这里 $z_1$ 在一个长度 $O(Z_1)$ 的区间，$Z_1=N/b_0$。由固定 $x=\ell+b_0z_1$ 的三因子分解重数，有 $|u_{d_1}(z_1)|\ll_\varepsilon N^\varepsilon$。系数允许同时包含所有 $q\mid x$，并允许依赖 $d_1,y,r$，例如平移后的 $f$ 及互补因子窗。它们与 $d_2$ 无关。右侧同理。长 Möbius 权、长对数和 Perron 权可放在这些和之外，在下列 Cauchy–Schwarz 中以其大小计。

对于非零 $\nu$，令 $c_\nu=(\nu,d_1)$。当 $d_2\asymp D_1$ 且 $(d_1,d_2)=1$ 变化时，$a=-s\nu\overline M\overline{d_2}\bmod d_1$ 只在模 $d_1$ 的 $c_\nu$ 倍数中取值，单个值重数为 $O(c_\nu)$。这是因为求逆置换单位类，而乘 $\nu$ 的纤维大小为 $c_\nu$。对这些 $a$ 用有限 Parseval，有

$$
\begin{aligned}
\sum_{c_\nu\mid a\bmod d_1}|U_{d_1}(a)|^2
&=\frac{d_1}{c_\nu}\sum_{z\bmod d_1/c_\nu}
\left|\sum_{z_1\equiv z\bmod d_1/c_\nu}u_{d_1}(z_1)\right|^2\\
&\ll_\varepsilon N^\varepsilon
\frac{d_1}{c_\nu} Z_1\left(1+\frac{Z_1 c_\nu}{d_1}\right)
\ll_\varepsilon N^\varepsilon Z_1^2 .
\end{aligned}
$$

这里 $Z_1>D_1$。这个估计同时数了不同 $q$ 的乘积 $qc$ 在同一个剩余类中的碰撞。乘重数界并对 $d_1$ 求和，使用

$$
\sum_{d_1\asymp D_1}(\nu,d_1)
\le\sum_{a\mid |\nu|}a\,\#\{d_1\asymp D_1:a\mid d_1\}
\ll D_1\tau(|\nu|),
$$

得到 $\sum_{d_1,d_2}|U_{d_1}(-s\nu\overline M\overline{d_2})|^2\ll_\varepsilon N^\varepsilon D_1 Z_1^2$。对右侧交换 $d_1,d_2$，再用 Cauchy–Schwarz，得到两侧短和乘积在 $d_1,d_2$ 上的绝对和至多为 $O_\varepsilon(N^\varepsilon D_1 Z_1^2)$。这些界对固定多项式范围内的全部非零 $\nu$ 一致。这个公因子平均在 $\nu=0$ 失去节省，因此零频仍用原密度估计。

积分长度为 $O(K)$，有 $b_0$ 个 $\ell$ 可选，$L\asymp b_0D_1^2$。固定 $b_0$ 时，得到

$$
O_\varepsilon\left(N^\varepsilon\frac{K Z_1^2}{D_1}\right)
=O_\varepsilon\left(N^\varepsilon\frac{K N^2}{b_0D_0}\right).
$$

允许的 $g,k$ 满足 $gk\mid b_0$，只损失 $N^\varepsilon$。对 $b_0$ 用调和和，对 $r,r'$ 用 $\sum|\sigma_r|=2$。记该频率的贡献为 $\mathcal F_\nu$，结论为

$$
\boxed{\quad
|\mathcal F_\nu|\ll_\varepsilon N^\varepsilon K N^2/D_0
=O_\varepsilon(N^{34/25+\varepsilon})
\quad(\nu\ne0).
\quad}
\tag{2}
$$

因而 $0<|\nu|\le N^{1/2}$ 全部加总为 $O_\varepsilon(N^{93/50+\varepsilon})$，低于 $N^{47/25}$。更一般地，任意与 $d,d'$ 无关、基数不超过 $N^{13/25-\eta}$ 的非零频率集合，均有 $O_\varepsilon(N^{47/25-\eta+\varepsilon})$。若固定单个 $b_0\ge G$，由 (2) 前的界还可分别处理基数不超过 $N^{3/5-\eta}$ 的频率集合。这个结论保留了远离对角的 $q,q'$ 筛选。

## 两个短相位同时退化的高频

在更窄的 $(qq',b_0)=1$ 子域，可以控制 $d_1d_2\mid\nu$ 的全部非零频率。写 $\nu=k_0d_1d_2$，则 (1) 的两侧短相位均为 $1$，其余相位为 $\mathrm e(-k_0(r+s\overline M\ell)/b_0)$。对固定 $y,d,q,r,\ell$，$c$ 在模 $b_0$ 的一个类内，单位条件再增加固定的模 $30030$。把该和换成对应密度乘整个 $c$ 区间的积分。由于 $|w|q b_0/N=o(1)$，步进指数和减积分的 $O(1)$ 界仍适用，平滑幅值有一致的有界变差。另一侧同理。

**控制进程替换误差。** 令 $a_*\asymp K N^{-1/4}$ 为 $h$ 窗中的最短过渡尺度。上述单侧进程误差的上界为 $O(1)$，作为 $y$ 的函数其总变差为 $O(1+a_*^{-1})$。为见此点，对 $y$ 求导后再对同一进程作分部求和。由 $t$ 截断产生的导数在短因子坐标中的上界和变差为 $O(a_*^{-1})$，且它在 $y$ 上只支撑在每个 $t$ 端点附近的 $O(1)$ 区间。这是因为整个短整数窗的宽度为 $O(N)$，给 $y$ 端点带来的变化仅为 $O(N/M)$。$\omega$ 的导数可用 $O(K^{-1})$ 单独吸收。未替换的短和及其积分模型在 $y$ 上的上界和总变差均为 $O(C/b_0)$，逐个 $c$ 使用 $t$ 截断的一致变差即可。故双侧乘积误差的总变差为 $O(C/(b_0 a_*))$。

现在 $y$ 的 Poisson 相位为 $\mathrm e(-k_0 y/b_0)$。按总变差分部积分，并对 $b_0$ 个 $\ell$ 求和，进程替换的误差每个 $k_0\ne0$ 至多为 $O(C b_0/(L a_* |k_0|))$。频率可以先截在固定的多项式范围，尾部由原短和及积分模型的平滑性剔除。对 $k_0$ 使用调和和，再对 $b_0,d,d',q,q'$ 加总，误差为

$$
O_\varepsilon(N^\varepsilon B_0 Q^2 C/a_*)
=O_\varepsilon(N^{271/150+\varepsilon}),
$$

其中 $B_0=N^{9/100}$、$Q=N^{2/3}$。

**控制双积分。** 积分后的短系数与 $\ell$ 无关，故 $\sum_{\ell\bmod b_0}\mathrm e(-s k_0\overline M\ell/b_0)$ 只保留 $b_0\mid k_0$，即 $\nu=jL$。此时 $\mathrm e(-jr)=1$。在左侧积分把 $c$ 平移 $s\rho_d(r)/q$ 后，$r$ 只出现在积分端点。同理，右侧的 $r'$ 也只出现在端点。用 $\sum\sigma_r=0$ 后，单侧积分作为 $y$ 的函数，上界和总变差均为 $O(CD_0/N)$。这是因为端点平移大小为 $O(D_0/q)$，并且固定短整数时 $t$ 截断在 $y$ 上的变差一致有界。对非零 $j$ 再分部积分，用 $|j|^{-1}$ 求和。此处 $\ell$ 求和和双进程密度合计给出 $1/b_0$，与 $L^{-1}$ 相乘成为 $(dd')^{-1}$。故双积分的总贡献为

$$
O_\varepsilon\!\left(N^\varepsilon \frac{N^2}{G}(D_0/N)^2\right)
=O_\varepsilon(N^{8/5+\varepsilon}).
$$

这样，既约子域的 $d_1d_2\mid\nu$ 频率也低于目标幂次。这里双侧分别与 $b_0$ 互素用在 $\ell$ 的完全平均。一般 $(q,q',b_0)=1$ 时，只有受限制的 $\ell$ 类，额外的非整数 $y$ 频率仍待估计。

## 高频截尾与余下的联合估计

平滑后的 $h$ 窗的最短过渡尺度为 $a_*=D_0\Delta T/M\asymp K N^{-1/4}$。固定其它参数，$j$ 阶导数的积分范数至多为 $O_j(K a_*^{-j})$。对 Poisson 积分反复分部积分，故在 $|\nu|>(L/a_*)N^{\epsilon_0}$ 的系数绝对和为任意幂小，其中 $\epsilon_0>0$ 固定。因 $b_0\ge G$，可以统一截在 $|\nu|\le N^{33/20+\epsilon_0}$。

于是问题集中到 $N^{13/25-\eta}$ 以上、自然 Poisson 截点以内的其余非零频率壳。对长度约 $V$ 的壳，逐频使用 (2) 只给出 $O_\varepsilon(VN^{34/25+\varepsilon})$。若采用这个逐频尺度，要达到目标还需在 $\nu$ 的带符号联合和中再节省 $VN^{-13/25+\eta}$ 的因子。逐侧 Parseval 用到了两个长除数逆元的分布，但在 Cauchy–Schwarz 后失去了不同 $\nu$ 的相位联系，因而不足以处理这个主体范围。

下一条明确的估计是对同一壳联合利用 $\mathrm e(-\nu y/L)$、(1) 的 CRT 常数相位与 $\mu(d)\mu(d')$，同时保留 $\sigma_r\sigma_{r'}$。当前已控制低非零频率、既约子域的双退化频率和远尾，完整真实 CRT 落点减零频密度的 $O(N^{47/25-\eta})$ 仍未证出。上述证明使用有限 Parseval、除数估计和 Poisson 求和，尚未形式化为 Lean。

把自然壳直接联合求和，可得到尺度 $K$ 的物理落点核。在单侧短相位退化、该侧单位且短调制较低的区域，能结合长 Möbius 和与对称步长差取得目标幂节省。[自然频率壳的推导](S-FOUR-PRIME-BALANCED-NATURAL-SHELL.md)
