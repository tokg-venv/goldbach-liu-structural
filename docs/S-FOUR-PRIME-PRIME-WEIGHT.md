# 在全部大除数范围内使用真实短素数

沿用[小互补因子上的 Möbius 和](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$、第二个 bump $f$ 和光滑窗 $\psi$。取 $Z=\lfloor N^{1/8}\rfloor$、$D=\lfloor N^{49/100}\rfloor$。在 Dirichlet GRH 下，整个 $d>D$ 范围的短变量权重都可从 $V_Z(m)=\Lambda(m)-\mathcal L_Z(m)$ 换成 $(\log m)\mathbf 1_{m\ {\rm prime}}$。这一步在每个二进采样模数的调制加权平方误差为 $O_\varepsilon(N^{-1/100+\varepsilon})$。

## 在互补因子上作光滑分割

对偶数 $n$ 且 $n/X$ 在 $\psi$ 的支撑内，令 $s=\pm1$，$y=n+sm$。短变量周期权的贡献为

$$
P_v(n)=\frac1{N\mathfrak S(N)}
 \sum_{m\ {\rm odd}} f(m/N)e(vm/N)\mathcal L_Z(m)
 \sum_{\substack{td=y\\d>D}}\mu(d)\log d .
\tag{1}
$$

取 $T=\lfloor N^{27/50}\rfloor$。固定光滑权 $\omega:[0,\infty)\to[0,1]$ 在 $[0,1]$ 上为 1、在 $[2,\infty)$ 上为 0。以 $\omega(t/T)$ 与 $1-\omega(t/T)$ 把 (1) 分为 $P_v^{(1)}(n)$ 与 $P_v^{(2)}(n)$。第一部分中 $t\le2T$，$d>D$ 自动成立。第二部分中 $t\ge T$，因而 $d\ll X/T$。

## 合并较小的互补因子

固定 $\mathcal L_Z$ 展开中的奇平方自由分母 $q\le Z$，令 $c=(d,q)$，并把 $t_0$ 定义为 $t$ 中所有素因子整除 $q$ 的最大因子。写 $d=ck$、$t=t_0 b$，则 $k,b$ 都与 $2q$ 互素。由于 $\mu(d)$ 只支撑平方自由的 $d$，有 $\mu(d)=\mu(c)\mu(k)$。固定 $c,t_0$ 后，既约分子 $a\bmod q$ 在 $m=s(ct_0bk-n)$ 上的加性字符，除去常数相位后，压缩到模 $r=q/(q,ct_0)$。与[原小互补因子估计](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#估计短变量的周期部分)一样，可用单位群的字符正交，将压缩字符诱导到模 $2q$。

这次不逐个 $b$ 取界。对一个诱导字符 $\chi$，系数在 Dirichlet 级数上分解为

$$
\left(\sum_{b\ge1}\frac{\chi(b)\omega(t_0b/T)}{b^z}\right)
\left(\frac{\log c}{L(z,\chi)}-\left(\frac1{L(z,\chi)}\right)'\right).
\tag{2}
$$

第二因子对应 $\mu(k)\log(ck)$。在 $\Re z=\sigma=1/2+\delta$ 上，GRH 的倒数 $L$ 函数界及 Cauchy 导数估计把该因子控制为 $O_{\delta,\varepsilon}(N^\varepsilon(1+|\Im z|)^\varepsilon)$。记第一因子为 $Q(z)$，其长度为 $O(T/t_0)$。对 $H\ge1$ 有

$$
\int_{-H}^H |Q(\sigma+i\gamma)|^2\,d\gamma
\ll_{\delta} (H+T/t_0)(\log(2N))^C .
\tag{3}
$$

直接展开可得 (3)。对角用 $\sum_{b\ge1}b^{-2\sigma}\ll_\delta1$，非对角用 $|\log b-\log b'|\gg |b-b'|/(T/t_0)$，再对差值的倒数求和。

令 $x_0=n/(ct_0)$、$\kappa=n/N\asymp K$。将 $bk$ 作为 Mellin 变量，沿 $\Re z=\sigma$ 反演，窗换元为 $x=x_0(1+su/\kappa)$。在调制带 $V\le|v|<2V$ 上，先截到 $|\gamma|\le C_f\kappa(1+V)$，零调制并入 $V=1$。对保留部分先在 $v$ 上作 Fourier Parseval，再令新变量为 $\log(1+su/\kappa)$ 并用实线 Plancherel。Jacobian 至多为 $O(\kappa)$，故该带的未加权平方和至多为

$$
O_{f,\varepsilon}\!\left(
 N^\varepsilon\frac{x_0^{2\sigma}}{\kappa}
 \int_{|\gamma|\le C_f\kappa(1+V)} |Q(\sigma+i\gamma)|^2\,d\gamma\right).
\tag{4}
$$

对截去的每个 dyadic 区间 $H<|\gamma|\le2H$，在 $u$ 中反复分部积分并用 (3) 和 Cauchy–Schwarz，单个 $v$ 的尾项至多为

$$
O_{f,A,\varepsilon}\!\left(
 N^\varepsilon\frac{x_0^\sigma}{\kappa}
 (\kappa/H)^A H^{1/2}(H+T/t_0)^{1/2}(1+H)^\varepsilon\right).
$$

这些尾项和 (4) 一起给出调制加权平方和

$$
O_{f,\varepsilon}\!\left(N^\varepsilon x_0
 \left(1+\frac{T}{t_0 K}\right)\right).
$$

这里先乘 $w_v\ll(1+V)^{-1}$，再对调制带求和，并取充分小的 $\delta$。在既约分子上用 Gauss 和的 Parseval。对 $c\mid q$ 和 $t_0$ 用 Minkowski，利用 $\sum_{c\mid q}c^{-1/2}\ll_\varepsilon N^\varepsilon$ 与 $\sum_{p\mid t_0\Rightarrow p\mid q}t_0^{-1/2}=\prod_{p\mid q}(1-p^{-1/2})^{-1}\ll_\varepsilon N^\varepsilon$。再对 $q\le Z$ 求和，得到

$$
\sum_{|v|\le R} w_v|P_v^{(1)}(n)|^2
\ll_{f,\varepsilon}N^\varepsilon\frac{Z^2X}{N^2}\left(1+\frac T K\right).
\tag{5}
$$

这里对互补因子的均方保留了 Dirichlet 多项式的结构。先逐个互补因子取绝对值会把括号放大到 $O(T)$。

## 对较大的互补因子换回长除数

在 $P_v^{(2)}(n)$ 中固定奇数 $D<d\ll X/T$，用 $m\equiv-sn\bmod d$ 取代 $dt=n+sm$。可对这个类中的全部 $m$ 求和，因为 $\mathcal L_Z(m)$ 在偶数上为零。短变量的光滑振幅是

$$
f(u)\bigl[1-\omega((n+sNu)/(dT))\bigr].
$$

导数落在 $\omega$ 的支撑时，$dT\asymp X$，故振幅的光滑范数一致有界。对 $\mathcal L_Z$ 的既约频率作 Poisson 求和。非主频率与零的距离至少为 $N/(2Zd)-|v|$。由于

$$
\frac{N T}{Z X}\asymp N^{43/200}\gg R,
$$

这些频率的贡献任意幂小，只剩 $q\mid d$ 的主积分。略去固定归一化 $\mathfrak S(N)^{-1}$，它为

$$
\sum_{\substack{q\le Z\\q\ {\rm odd}}}
 \frac{\mu(q)c_q(n)}{\varphi(q)}
 \sum_{\substack{d>D\\q\mid d}}\frac{\mu(d)\log d}{d}\,
 I_{v,n}(d),\qquad
 I_{v,n}(d)=\int f(u)e(vu)\bigl[1-\omega((n+sNu)/(dT))\bigr]\,du .
\tag{6}
$$

有 $|I_{v,n}(d)|\ll_f1$ 和 $|\partial_d I_{v,n}(d)|\ll_f1/d$。在非零的平方自由 $q$ 上写 $d=qk$，$\mu(qk)=\mu(q)\mu(k)\mathbf 1_{(q,k)=1}$。GRH 下的 $\sum_{k\le U}\mu(k)\mathbf 1_{(q,k)=1}\ll_\varepsilon(qU)^\varepsilon\sqrt U$ 由倒数 $L$ 函数界和 Perron 位移得到。具体可在半整数处取截断高度 $U^2$，从 $\Re z=1+1/\log(2U)$ 移到 $1/2+\delta$，再将小幂并入 $\varepsilon$。分部求和给出 (6) 内层为 $O_\varepsilon(N^\varepsilon/\sqrt{Dq})$。最后用 $|c_q(n)|\le\varphi(q)$，故

$$
|P_v^{(2)}(n)|\ll_{f,\varepsilon}N^\varepsilon\sqrt{Z/D}.
\tag{7}
$$

## 合并与剩余目标

对 (5) 和 (7) 在任一二进模数 $M_a$ 上取样，乘 $(M_a/N)\psi(n/X)$ 并求和。取样的总权重为 $O(K)$。所得平方误差至多为

$$
O_{f,\psi,\varepsilon}\left(
N^\varepsilon\left[\frac{Z^2K^2}{N}+\frac{Z^2KT}{N}+\frac{KZ}{D}\right]\right)
=O_{f,\psi,\varepsilon}(N^{-1/100+\varepsilon}).
$$

三项指数分别为 $-7/20,-1/100,-33/200$。短变量的真素数幂也可用[已有的界](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#估计短变量的周期部分)剔除。按能量平方根比较，最高层和低阶截点都可把 $V_Z(m)$ 换成真实素数权重，且不再区分互补因子大小。

因此硬距离段的剩余充分条件可以全部写成真实短素数、长除数的 $\mu(d)\mu(e)\log d\log e$ 及落点奇偶的相关。此前的长除数门槛 $d,e>D$ 仍适用。上述论证消去了周期模型在大互补因子区间里的贡献，剩余素数与 Möbius 的联合相消以及逐调制的 $o(1/\log N)$ 均未证出。推导尚未形式化为 Lean。

对于较小的互补因子，可以再剔除由两个小 Möbius 因子生成的卷积项，界在最高阶与其他二进采样模数上一致。[最高阶的小因子卷积](S-FOUR-PRIME-TWO-FACTORS.md)
