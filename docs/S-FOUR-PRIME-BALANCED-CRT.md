# 最高阶平衡块的 CRT 联合平均

沿用[同落点 Type II–II](S-FOUR-PRIME-TYPE-II.md)的记号。取 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$M=N/2$、$Y=2K$，并固定

$$
t,u\asymp T=N^{9/25},\qquad g=(d,e)\asymp G=N^{2/25},
\qquad [d,e]\asymp N^{8/5}.
$$

在短支撑上令 $m=abc$、$m'=a'b'c'$，所有六个因子都在 $N^{1/3}$ 的固定比例区间内。两侧短权记为 $W(m)=\sum_{abc=m}\mu(a)\Lambda(b)$、$W'(m')=\sum_{a'b'c'=m'}\mu(a')\Lambda(b')$，只在各自的平衡区间内求和。保留 $(mm',M)=1$、$Mh+sm=td$、$Mh+sm'=ue$、两个长权 $\mu(d)\mu(e)\log d\log e$ 及固定主距离 $J<|m-m'|\le2J$，其中 $J\asymp N$。从采样范围 $h\asymp K$ 得 $d,e\asymp N^{21/25}$。以下各界都用**未归一化**尺度。最高阶的归一化因子是 $M/(N^3\mathfrak S(N)^2)\asymp N^{-2}$。

## 按互补因子公因子联合计数

令 $v=(t,u)\asymp V$，$P_0=g[t,u]$，$t_0=t/v$、$u_0=u/v$。依原 CRT 展开，每个兼容的 $(g,t,u,m,m')$ 给出模 $P_0$ 的唯一代表 $h_0$。即使取掉 $\psi$，$tu\,g[d,e]\asymp (NK)^2$ 仍把 $h_0$ 限制在 $h_0\asymp K$，因为 $Mh_0+sm,Mh_0+sm'$ 的差为 $O(N)$。因此对某一 Fourier 部分使用逐点系数绝对和时，外层只须数 $O(K)$ 个落点，而每组只数一次。

先估计这一壳去掉 Fourier 系数后的绝对质量。$(t,u)\asymp V$ 的有序对数至多为

$$
\sum_{V\le v<2V}O((T/v)^2)\ll T^2/V .
$$

固定 $h,g,t,u$，两个短整数分别在模 $gt,gu$ 的一个类内。因 $GT\ll N$，两侧各至多有 $O(N/(GT))$ 个整数。每个短整数的三因子权以及两个长除数权都可用 $N^\varepsilon$ 吸收。于是这一壳的未归一化绝对质量至多为

$$
B(V)\ll_\varepsilon N^{2+\varepsilon}\frac{K}{G V}.
\tag{1}
$$

这一计数保留了 $t,u$ 共因子带来的 $V^{-1}$。它可在乘回 CRT Fourier 权前使用。

## 双大分母内可剔除的频率

沿用[原奇偶核](S-FOUR-PRIME-TYPE-II.md#剔除-crt-奇偶核中的小既约分母)

$$
H_{P_0}(h_0)=
\frac{Y}{P_0}\sum_{\nu\in\mathbb Z}\widehat\psi\!\left(Y(\nu/P_0-1/2)\right)
\mathrm e(\nu h_0/P_0).
\tag{2}
$$

在 $v\asymp V$ 时有 $P_0\asymp GT^2/V$、$t_0,u_0\asymp T/V$。任一侧的既约分母不超过 $Z$ 时，原式 (8) 给出的系数绝对和至多为

$$
\ll_\varepsilon N^\varepsilon\left(\frac{K V}{GT^2}+\frac{Z V}{T}\right).
$$

乘 (1) 后 $V$ 消失。在对数多个壳上加总，未归一化贡献满足

$$
\boxed{
|S_{\min\le Z}|
\ll_\varepsilon N^{2+\varepsilon}
\left(\frac{K^2}{G^2T^2}+\frac{K Z}{G T}\right)
\ll_\varepsilon N^\varepsilon\bigl(N^{38/25}+ ZN^{44/25}\bigr).
}
\tag{3}
$$

这一步作用于保留着两个长 Möbius 权的原和。取 $Z=N^{23/100}$，得 $O_\varepsilon(N^{2-1/100+\varepsilon})$，因而剔除了原来双大分母中一侧介于 $N^{1/50}$ 与 $N^{23/100}$ 的频率。一般地，取 $Z=N^{6/25-\delta}$ 可得到固定幂节省。

若两侧同时满足既约分母分别不超过 $Z_1,Z_2$，则 $\nu$ 是 $(t_0/d_1)(u_0/d_2)$ 的倍数，其中 $d_1\mid t_0,d_2\mid u_0$ 且 $d_i\le Z_i$。这里使用了 $(t_0,u_0)=1$。同样的 Schwartz 计数给出系数绝对和 $\ll_\varepsilon N^\varepsilon(Y/P_0+Z_1 Z_2/(t_0u_0))$。乘 (1) 后得到

$$
|S_{\mathrm{both}}(V)|\ll_\varepsilon N^\varepsilon
\bigl(N^{38/25}+N^{7/5}VZ_1 Z_2\bigr).
\tag{4}
$$

例如 $V\le N^{1/25}$ 时，两侧可以同时取到 $Z_1=Z_2=N^{27/100}$，仍有 $O_\varepsilon(N^{2-1/50+\varepsilon})$。这个联合估计包含了两侧分母都超过 $N^{23/100}$ 的部分。

**单侧投影的精确检验。** 对 $k\mid P_0$，把 (2) 限制到 $k\mid\nu$，等于

$$
\frac1k\sum_{i=0}^{k-1}H_{P_0}(h_0+iP_0/k).
\tag{5}
$$

若 $k\mid t_0$ 或 $k\mid u_0$，则 $P_0/k\gg GT\gg K$。在 $h_0\asymp K$ 时只有 $i=0$ 可命中，故投影恰为 $H_{P_0}(h_0)/k$。特别地，当 $t_0,u_0$ 是不同的素数且均超过所取阈值时，双大分母部分精确为

$$
\left(1-\frac1{t_0}-\frac1{u_0}\right)H_{P_0}(h_0)
+\frac{1}{t_0u_0}H_{g v}(h_0).
$$

在这个例子里，双大分母核仍带有接近单位系数的原奇偶权。式 (3)、(4) 的节省来自对 $t,u$ 及频率的联合计数。

## 保持长除数的奇偶配对

先按 (3) 加回任一侧分母至多 $N^{23/100}$ 的项，使 Fourier 核恢复为 $(-1)^h\psi(h/Y)$，误差为 $O_\varepsilon(N^{2-1/100+\varepsilon})$。若已经用 (4) 剔除了双中等分母，也可按其估计加回。若此前已剔除 $(n+sm,n+sm')>KN^\eta$，可用[原绝对计数](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#剩余的相关)加回这部分，取 $\eta=1/100$ 时付出同样的误差。这样可直接在完整的 $h$ 采样格上配对。

令 $A=30030$，令 $r$ 为正奇数，$r\le H_*=\lfloor N^{1/25}\rfloor$。对 $d$ 定义

$$
k_d(r)=A\,\operatorname{nint}(Mr/(Ad)),\qquad
\rho_d(r)=d\,k_d(r)-Mr ,
$$

其中 $\operatorname{nint}$ 表示最近整数，故 $|\rho_d(r)|\le Ad/2$。对 $e$ 同样定义。对大 $j$ 有 $A\mid M$，所以以下映射保持短变量与 $M$ 的互素限制及奇性：

$$
\mathcal T_r:(h,t,u,m,m')\mapsto
\bigl(h+r,\ t+k_d(r),\ u+k_e(r),\
m+s\rho_d(r),\ m'+s\rho_e(r)\bigr).
\tag{6}
$$

在固定 $d,e$ 的整除格上，这是一个双射。两个长权及合并模数由 $d,e$ 决定，$(-1)^{h+r}=-(-1)^h$。令 $\mathcal G$ 包含两个长权、$\psi$、两个平滑短窗、调制及 $t,u$ 和距离截断。把余下的短权 $W(m)W'(m')$ 单独保留。设 $S$ 为加回 Fourier 小分母后的带符号原和。定义

$$
\mathcal D_r=\sum (-1)^h\mathcal G\,
\bigl[W(m)W'(m')-
W(m+s\rho_d(r))W'(m'+s\rho_e(r))\bigr]
$$

为同一个格上的一阶差。对每个这样的 $r$，有

$$
2S=\mathcal D_r+O_\varepsilon(N^{49/25+\varepsilon}).
\tag{7}
$$

**几何误差。** 换元后须估计 $\mathcal G-\mathcal G\circ\mathcal T_r$。先用固定 $h$、$g$ 的计数得到全部绝对质量 $O_\varepsilon(N^{2+\varepsilon}K/G)=O_\varepsilon(N^{53/25+\varepsilon})$。在格上的位移有 $|\rho_d|+|\rho_e|\ll N^{21/25}$。由于物理距离段固定且远离零，$\sum_{|w|\le R}(1+|w|)^{-1}\mathrm e(wx)$ 及其对 $x$ 的一阶导数都一致有界。导数界来自 $\sum_{w\le R}(w/(1+w))\mathrm e(wx)$ 的 Abel 求和与几何级数界。因此在保留内段时，两个短窗及调制的变动为 $O(N^{-4/25})$，给出 $O_\varepsilon(N^{49/25+\varepsilon})$。采样窗的变动为 $O(r/K)$，贡献为 $O_\varepsilon(rN^{48/25+\varepsilon})$。

硬距离边界只需数 $|m-m'|$ 距某个端点 $O(N^{21/25})$ 的项。固定 $h,g,m$ 后，$m'$ 在同一个模 $g$ 的类内，故边界质量至多为 $O_\varepsilon(KN^{1+21/25+\varepsilon}/G)=O_\varepsilon(N^{49/25+\varepsilon})$。在 $t$ 或 $u$ 的硬边界，只有 $O(1+rN^{4/25})$ 个互补因子会变动。对固定 $h,g,t$ 数 $m$ 在模 $gt$ 的类，再对 $m'$ 用模 $g$ 的计数，得到 $O_\varepsilon(rN^{48/25+\varepsilon})$。这些估计也适用于平移后的扩展区间。因 $r\le N^{1/25}$，总误差满足 (7)。

于是可以把余下目标改写为对 $\mathcal D_r$ 在这些奇数 $r$ 上的平均取得 $O(N^{2-\delta})$。短权在此处仍由真实的平衡三因子系数给出，不能用光滑窗的变动界来替换。长 Möbius 权在整个配对中一直保留。

## 可删除的退化及未闭合的估计

**短变量共享因子。** 若 $(m,m')>H$，按共同除数 $w>H$ 求和。固定 $g,w$ 时，兼容要求 $(g,w)\mid Mh$。因 $(g,M)=1$，若 $b=(g,w)$，只有 $O(K/b)$ 个 $h$。两短整数在同一模 $[g,w]$ 的类内，且 $m\ne m'$ 强制 $[g,w]\ll N$。于是未归一化绝对质量至多为

$$
N^{2+\varepsilon}K
\sum_{g\asymp G}\sum_{b\mid g}\frac1{b g^2}
\sum_{z>H/b}z^{-2}
\ll_\varepsilon N^{2+\varepsilon}\frac{K}{G H}.
$$

例如 $H=N^{13/100}$ 时给出 $O_\varepsilon(N^{2-1/100+\varepsilon})$，包括两组共享一个大小约 $N^{1/3}$ 的因子。

**配对位移接近。** 固定 $r\le H_*$，若 $|\rho_d(r)|\le B_*$，则 $d$ 整除 $\ll B_*+1$ 个可能的 $Mr+\rho_d$。逐个 $d,h$ 数 $m$ 在模 $d$ 的类，再按 $g\mid d$ 数 $m'$ 在模 $g$ 的类，界为 $O_\varepsilon(N^{32/25+\varepsilon}(1+B_*))$。若 $|\rho_d(r)-\rho_e(r)|\le B_*$，其差是 $g$ 的倍数。固定 $d,g$ 后有 $O(1+B_*/G)$ 个差值，每个差值使 $e$ 整除 $d k_d(r)-(\rho_d-\rho_e)$。再数两侧短变量在模 $d,e$ 的类，得 $O_\varepsilon(N^{34/25+\varepsilon}(1+B_*/G))$。取 $B_*=N^{7/10}$，两种退化都为 $O_\varepsilon(N^{2-1/50+\varepsilon})$，保留任意一致有界的奇偶核或短权差分时也成立。

完整块仍需在大分母频率上控制共同 CRT 落点与 $\mu(d)\mu(e)$ 的联合相关，或等价地对 (7) 的短权差在保留两侧长权后取平均。例如可先把括号拆为两项，各只含一侧的平移差，并证明其不超过 $O(N^{2-\delta})$。目前没有这样的均匀界。直接取绝对值只能得到 $O_\varepsilon(N^{53/25+\varepsilon})$，仍需超过 $N^{3/25}$ 的额外节省。本文剔除了真实双大分母块内的若干区域，也把其余部分归约为保持长权的差分估计。完整的平衡 Type II–II 尚未闭合，以上推导尚未形式化为 Lean。

对称步长平均后，可先分离单侧差分，再按短因子乘积展开平方。同模数、近模数及若干公因子碰撞可剔除，小公因子既约部分的零频密度也低于所需指数。[差分侧的同余碰撞平方和](S-FOUR-PRIME-BALANCED-DIFFERENCE.md)
