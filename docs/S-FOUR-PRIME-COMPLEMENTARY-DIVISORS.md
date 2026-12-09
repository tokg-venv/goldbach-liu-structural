# 小互补因子上的 Möbius 和

沿用[大除数与调制均方](S-FOUR-PRIME-LARGE-DIVISORS.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、第二个 bump $f$、$w_v=(1+|v|)^{-1}$ 和非负光滑窗 $\psi$。取长除数门槛 $D=\lfloor N^{49/100}\rfloor$。在 Dirichlet GRH 下，若长除数的互补因子不超过 $N^{1/3}$，可以从短变量权重中去掉整个有限 Ramanujan 和，改用真实素数权重。这个替换在每个二进采样模数上的加权平方误差为 $O_\varepsilon(N^{-1/60+\varepsilon})$。

## 截断与互补因子

把 Ramanujan 截断取回 $Z=\lfloor N^{1/8}\rfloor$，记

$$
\mathcal L_Z(m)=(1-(-1)^m)\sum_{\substack{q\le Z\\q\ {\rm odd}}}
 \frac{\mu(q)c_q(m)}{\varphi(q)},\qquad V_Z(m)=\Lambda(m)-\mathcal L_Z(m).
$$

对大除数的归约仍可用这个 $Z$。在旧的逐点圆法替换中，误差为 $O_\varepsilon(Z^{-1}N^\varepsilon+Z\sqrt{(K+R)/N}N^\varepsilon)$。在把除数门槛升到 $D$ 时，Poisson 分离条件是 $N/(2ZD)\gg R$，加权平方和界中的截断尾项是 $K/Z^2=O(N^{-1/20})$。因此[旧的充分条件](S-FOUR-PRIME-LARGE-DIVISORS.md#硬距离段所需的剩余估计)仍成立，取上述 $Z,D$。

在偶数落点 $n\asymp X$，写 $y=n+sm$、$s=\pm1$、$m$ 为奇数。长变量保留的权重为

$$
U_{>D}(y)=-\sum_{\substack{d\mid y\\d>D}}\mu(d)\log d.
$$

当互补因子 $t=y/d$ 不超过 $T=\lfloor N^{1/3}\rfloor$ 时，$d=y/t>D$ 自动成立。要估计短变量的周期模型在这一范围的贡献，只需估计

$$
P_v(n)=\frac1{N\mathfrak S(N)}
 \sum_{m\ {\rm odd}} f(m/N)e(vm/N)\mathcal L_Z(m)
 \sum_{\substack{td=n+sm\\t\le T}}\mu(d)\log d.
\tag{1}
$$

下面证明

$$
\sum_{|v|\le R}w_v|P_v(n)|^2
\ll_{f,\varepsilon} N^\varepsilon\,\frac{Z^2XT}{N^2}
\tag{2}
$$

对所有相关 $n$ 一致。

## 移动窗里的调制 Möbius 均方

固定奇数 $t\le T$，以及 $c\le Z$ 和模数不超过 $2Z$ 的 Dirichlet 字符 $\chi$。令

$$
\kappa=n/N\asymp K,\qquad y_0=n/(tc),\qquad
u(x)=s(tc\,x-n)/N.
$$

在 Dirichlet GRH 下，

$$
\sum_{|v|\le R}w_v\left|
 \sum_{k\ge1}\mu(k)\chi(k)\log(ck) f(u(k))e(vu(k))
 \right|^2
\ll_{f,\varepsilon}N^\varepsilon y_0.
\tag{3}
$$

这里用到 $1/L(\sigma+i\gamma,\chi)\ll_{\delta,\varepsilon}(q(2+|\gamma|))^\varepsilon$，其中 $\sigma=1/2+\delta$、$\delta>0$ 固定，$q$ 是字符模数。为说明其一致性，原始非主字符的 $\log L$ 在 $\Re s>1/2$ 有从 $\Re s=2$ 延拓的解析分支。用 Borel–Carathéodory 从右侧圆盘得到固定左线 $\Re s=1/2+\delta/2$ 上的 $O_\delta(\log(q(2+|\Im s|)))$ 界。右线 $\Re s=2$ 上的界为 $O(1)$。在目标高度附近乘高斯因子再作三线插值，得固定内部线上 $O_\delta((\log(q(2+|\gamma|)))^{1-\eta})$，其中 $\eta>0$。原始主字符可先消去 $\zeta$ 在 $1$ 的极点，非原始字符的有限 Euler 因子也吸入任意小幂。

对光滑窗作 Mellin 反演，并移到 $\Re s=\sigma$。令 $x=y_0(1+s u/\kappa)$，Mellin 积分可写成

$$
\frac{y_0^\sigma}{2\pi\kappa}
\int_{\mathbb R}\frac{y_0^{i\gamma}}{L(\sigma+i\gamma,\chi)}
\int b(u)e(vu)e^{i\gamma\log(1+s u/\kappa)}\,du\,d\gamma ,
\qquad
b(u)=f(u)(1+s u/\kappa)^{\sigma-1}\log(cy_0(1+s u/\kappa)).
$$

在二进带 $V\le |v|<2V$ 中，保留 $|\gamma|\le C_f\kappa(1+V)$，零调制并入 $V=1$。其余部分的 $u$ 相位导数大小为 $\gg_f|\gamma|/\kappa$，高阶导数也一致受控。反复分部积分后，该尾项对每个 $v$ 为 $O_{f,A,\varepsilon}(N^\varepsilon y_0^\sigma(1+V)^{-A})$。对保留部分先在整数 $v$ 上作 Fourier Parseval，再换变量 $z=\log(1+s u/\kappa)$，最后对 $\gamma$ 用实线 Plancherel。由于 $|du/dz|\ll\kappa$，$\gamma$ 区间长度为 $O_f(\kappa(1+V))$，所得未加权平方和为 $O_{f,\varepsilon}(N^\varepsilon y_0^{2\sigma}(1+V))$。乘 $O((1+V)^{-1})$ 后对二进带求和，并选取足够小的 $\delta$，即得 (3)。

## 估计短变量的周期部分

在 (1) 中先固定 $t$ 和 Ramanujan 分母 $q$，令 $m=s(td-n)$。对既约分子 $a\bmod q$，指数 $e(am/q)$ 给出 $e(-as n/q)e(as td/q)$。按 $c=(d,q)$ 分组。因 $\mu(d)$ 只支撑平方自由数，可写 $d=ck$、$(k,2q)=1$，并分离 $\mu(c)$。令 $r=q/(q,tc)$。映射 $a\mapsto astc/(q,tc)\bmod r$ 在单位类上等重覆盖。把这个模 $r$ 的加性字符在单位群上写成乘法字符，再诱导到模 $2q$，恰好保留 $(k,2q)=1$ 的限制。

对既约分子平均平方时，Gauss 和的平方总和为 $\varphi(r)^2$。因此由 (3)，每个 $c$ 的分子均方和调制加权均方合计的平方根至多为 $O_\varepsilon(N^\varepsilon\sqrt{X/(tc)})$。对 $c\mid q$ 用 Minkowski，$\sum_{c\mid q}c^{-1/2}\ll_\varepsilon N^\varepsilon$。Ramanujan 系数里的 $1/\varphi(q)$ 恰好用来取既约分子平均，可由 Cauchy–Schwarz 控制。再对 $q\le Z$ 和 $t\le T$ 求和，得到

$$
\left(\sum_{|v|\le R}w_v|P_v(n)|^2\right)^{1/2}
\ll_{f,\varepsilon}N^\varepsilon\frac{\sqrt X}{N}\,
 Z\sum_{t\le T}t^{-1/2}
\ll_{f,\varepsilon}N^\varepsilon\frac{Z\sqrt{XT}}N .
$$

这就是 (2)。对 $n=M_a h$ 加上归一化 $(M_a/N)\psi(n/X)$，增加的因子至多为 $O(K)$。故该替换的加权平方误差为

$$
O_{f,\psi,\varepsilon}\left(N^\varepsilon\,\frac{Z^2K^2T}{N}\right)
=O_{f,\psi,\varepsilon}(N^{-1/60+\varepsilon}) .
$$

把 $\Lambda(m)$ 进一步限制到素数 $m$ 时，短变量的真素数幂质量为 $O(\sqrt N(\log(2N))^C)$。用长变量除数函数上界，这一步的加权平方误差为 $O_\varepsilon(KN^{-1+\varepsilon})$。所以可把小互补因子区间的短权重换成 $(\log m)\mathbf 1_{m\ {\rm prime}}$。在所有二进模数上比较能量平方根，最高层以及低阶截点均可作此替换。

## 剩余的相关

在除数展开中也可略去两个完整长变量 $n+sm,n+sm'$ 的公因子超过 $G=KN^\eta$ 的项，其中 $\eta>0$ 固定。先删重复短变量 $m=m'$。此时该公因子整除 $m-m'$，且 $\ll N$。固定落点后，对每个 $G<g\ll N$，两个整除条件把 $m,m'$ 放在同一个模 $g$ 的类中。所有除数对及其系数可由除数函数的 $N^\varepsilon$ 界吸收。因此一个层级的绝对误差至多为

$$
O_{f,\psi,\varepsilon}\left(KN^{-2+\varepsilon}
 \sum_{G<g\ll N}(1+N/g)^2\right)
=O_{f,\psi,\varepsilon}\bigl(KN^\varepsilon(G^{-1}+N^{-1})\bigr).
$$

对所有调制加权和层级求和只增加对数因子。这个范围囊括了 $(d,e)$、$(t,u)$ 及两个交叉因子的公因子过大的项，其中 $td=n+sm$、$ue=n+sm'$。

剩下的小互补因子区间已经归约为真实短素数与 $\mu(d)$ 的相关，仍需把它与另一长变量的 Möbius 权及落点奇偶一起估计。$t>N^{1/3}$ 的区间仍用原中心化短权重。上述替换没有证明剩余高阶总和趋零，也没有给出逐调制的 $o(1/\log N)$。推导尚未形式化为 Lean。

将较小的互补因子合并成 Dirichlet 多项式，再对其余项换回长除数并作 Poisson 求和，可在全部互补因子范围内换成真实短素数权重。[全范围的权重替换](S-FOUR-PRIME-PRIME-WEIGHT.md)
