# 平衡块差分侧的同余碰撞平方和

沿用[最高阶的奇偶配对](S-FOUR-PRIME-BALANCED-CRT.md#保持长除数的奇偶配对)。取 $M=N/2$、$K\asymp N^{1/5}$、$G=N^{2/25}$、$T=N^{9/25}$、$D_0=N^{21/25}$。仍在 $g\asymp G$、$t,u\asymp T$、$d,e\asymp D_0$ 的平衡块上，所有短因子 $a,b,c$ 及另一侧对应因子都在 $N^{1/3}$ 的固定比例区间内。以下平方和均为未归一化量，对 $h,g$ 求和，对步长 $r$ 取平均。

## 先平均奇数步长，再取平方

设 $H_*=\lfloor N^{1/25}\rfloor$，取对称的奇数集 $\mathcal R=\{r:0<|r|\le H_*,\ r\text{ 奇}\}$。写 $W_r(m;d)=W(m+s\rho_d(r))$。最近整数换元 $\mathcal T_r$ 对负 $r$ 仍成立，且 $\mathcal T_{-r}=\mathcal T_r^{-1}$。记 $\mathcal B(F,F')$ 为含两个长 Möbius 权、固定距离核和 $(-1)^h$ 的原双线性和。恢复完整奇偶核后的平衡块为 $S=\mathcal B(W,W')$。

将 $\mathcal B(W_r,W')$ 用 $\mathcal T_r$ 换元，得到

$$
\mathcal B(W_r,W')=-\mathcal B(W,W'_{-r})+
O_\varepsilon(N^{49/25+\varepsilon}).
$$

误差沿用原奇偶配对的几何界，因为 $W,W'$ 及其平移逐点都是 $O_\varepsilon(N^\varepsilon)$。两边对对称的 $\mathcal R$ 平均。令 $\overline W$ 表示同一长除数上的步长平均，便有

$$
2S=\mathcal B(W-\overline W,W')+
\mathcal B(W,W'-\overline W')+
O_\varepsilon(N^{49/25+\varepsilon}).
\tag{1}
$$

因此两个方向均可把平均放在差分侧，另一侧取原短权。前一轮恢复完整奇偶核的误差 $O_\varepsilon(N^{2-1/100+\varepsilon})$ 仍单独计入。置 $\sigma_0=1$、$\sigma_r=-1/|\mathcal R|$（$r\in\mathcal R$），则 $\sum_r\sigma_r=0$、$\sum_r|\sigma_r|=2$。

用 $\sum_{k\mid(d/g,e/g)}\mu(k)$ 分离精确公因子条件。固定 $g,k$ 后，长除数分别满足 $gk\mid d,e$。在精确公因子条件成立时，合并模数为 $de/g$，故可以对这个乘积截断用半整数 Perron 分离。

距离截断可用宽度 $\lambda=N^{-3/20}$ 的平滑卷积过渡。区别局限于距两个距离端点 $O(\lambda N)$ 的短整数差。固定 $h,g,m$ 后在模 $g$ 的一个类里数 $m'$，故原和与 (1) 中的两项各付出 $O_\varepsilon(N^\varepsilon(KN^2\lambda/G+KN))=O_\varepsilon(N^{197/100+\varepsilon})$。平滑距离权的 Fourier 系数至多为 $O_B((1+|w|)^{-1}(1+\lambda|w|)^{-B})$。再乘原调制核，其频率只平移 $R\le N^{21/100}$。所以系数绝对和只损失对数次幂，而 $|w|>N^{6/25}$ 的绝对和为任意幂小。这样只须研究 $|w|\le N^{6/25}$ 的分离模态。设 $z$ 为 Perron 参数（$\Re z\ge0$），差分侧写为

$$
A_\sigma(h,g,k;w,z)=
\sum_{\substack{d\asymp D_0\\gk\mid d,\ (d,M)=1}}
\mu(d)\log d\,d^{-z}
\sum_{t\in I_T} f(m/N)\mathrm e(wm/N)
\sum_r\sigma_r W(m+s\rho_d(r)),
\qquad m=s(dt-Mh).
\tag{2}
$$

$I_T$ 为互补因子的固定比例区间。若原短权另有限制 $(m,M)=1$，可并入 $W$，因为 $\rho_d(r)\equiv0\bmod 30030$。另一侧用 $r=0$ 的原短权，保留另一长 Möbius 权。取非负光滑窗 $\omega(h/K)$ 覆盖原采样窗，记

$$
E_\sigma(w,z)=\sum_{h,g,k}\omega(h/K)|A_\sigma(h,g,k;w,z)|^2 .
$$

原和在这一步仍含 $(-1)^h\mu(k)$。取 Cauchy–Schwarz 后，平方和里 $(-1)^h$ 的绝对值为 $1$。固定 $h,g,k$ 时，每侧短整数在一个模 $gk$ 的类内。对固定短整数，长除数与剩余因子的选择只损失 $N^\varepsilon$，故原短权侧的平方和至多为 $O_\varepsilon(N^{53/25+\varepsilon})$。这里 $gk\ll D_0<N$，对 $k$ 求平方和用 $\sum k^{-2}\ll1$。因此若对两种差分侧统一取得 $E_\sigma(w,z)\ll N^{47/25-\eta}$，便可由 (1) 得到整个平衡块的幂节省。需要对实际的 Fourier 和 Perron 参数一致。

## 按不同的短因子乘积展开

令 $Q=N^{2/3}$、$C=N^{1/3}$，合并短权中 $ab=q$ 的系数为 $\alpha(q)=\sum_{ab=q}\mu(a)\Lambda(b)$，其中仍保留原来的两个因子区间。展开 (2) 的平方后，两组记为 $x=qc=m+s\rho_d(r)$、$x'=q'c'=m'+s\rho_{d'}(r')$，其中 $q,q'\asymp Q$、$c,c'\asymp C$。写 $\widetilde t=t+k_d(r)$、$\widetilde t'=t'+k_{d'}(r')$，则

$$
d\widetilde t=M(h+r)+s x,\qquad d'\widetilde t'=M(h+r')+s x'.
\tag{3}
$$

两条条件对 $h$ 给出模 $d,d'$ 的 CRT。令 $b_0=(d,d')$，兼容当且仅当

$$
x-x'\equiv-sM(r-r')\pmod{b_0}.
\tag{4}
$$

兼容时的周期是 $[d,d']\gg K$。平方展开的系数包括 $\sigma_r\sigma_{r'}\alpha(q)\overline{\alpha(q')}\mu(d)\mu(d')$。下节的绝对计数只对所列的碰撞区域使用。

对固定 $h,g,r,x$，式 (3) 中 $d$ 是一个已知正整数的除数，固定 $d$ 后 $t$ 唯一。平方中再对公共的 $k$ 加总，也只增加除数重数。故在计数时可暂放开 $gk\mid d,d'$ 到 $g\mid d,d'$，以 $N^\varepsilon$ 吸收这些重数。

## 已在目标指数以下的碰撞

**同模数与近模数。** 固定 $g,q,q',r,r'$，记 $b=(g,q)$、$b'=(g,q')$、$j_0=(b,b')$。两侧 $c,c'$ 分别在模 $g/b,g/b'$ 的一个类内，各至多有 $O(Cb/g)$、$O(Cb'/g)$ 个取值。可行 $h$ 必满足 $h\equiv-r\bmod b$ 且 $h\equiv-r'\bmod b'$，故有 $O(K/[b,b'])$ 个，兼容要求 $j_0\mid r-r'$。这里 $[b,b']\mid g\ll K$。所以固定这些参数的计数至多为

$$
O\!\left(\frac{K C^2 j_0}{g^2}\right).
\tag{5}
$$

对 $|q-q'|\le Z$ 加总时，可用 $j_0\le\sum_{j\mid g,\ j\mid q,\ j\mid q'}j$。每个 $j\mid g$ 给 $O((Q/j)(1+Z/j))$ 对，故在步长平均后得到

$$
E_{\sigma,\ |q-q'|\le Z}\ll_\varepsilon
N^\varepsilon\frac{K C^2 Q}{G}(1+Z)
\ll_\varepsilon N^{109/75+\varepsilon}(1+Z).
\tag{6}
$$

这里以及下文的子区域估计均指对应展开项的绝对质量。取 $Z=0$ 得同模数界，取 $Z=N^{2/5}$ 得 $O_\varepsilon(N^{139/75+\varepsilon})$。

**接近的互补因子。** 固定 $h,g,\widetilde t,\widetilde t',r,r'$，两侧 $x,x'$ 在模 $g\widetilde t,g\widetilde t'$ 的一个类内，各有 $O(N/(GT))$ 个取值。由于 $|k_d(r)|\ll N^{1/5}\ll T$，两个变换后的互补因子仍在 $T$ 的固定比例区间内。故 $|\widetilde t-\widetilde t'|\le Z_1$ 的部分为 $O_\varepsilon(N^{44/25+\varepsilon}(1+Z_1))$。取 $Z_1=N^{1/10}$ 得 $O_\varepsilon(N^{93/50+\varepsilon})$。另外，$d=d'$ 时直接在模 $d$ 的类中数两侧短整数，得到 $O_\varepsilon(KN^2/D_0\cdot N^\varepsilon)=O_\varepsilon(N^{34/25+\varepsilon})$。

**大的共同因子。** 在 $(x,x')\ge B$ 的部分，取共同除数 $v\ge B$，令 $b=(g,v)$。可行 $h$ 至多有 $O(K/b)$ 个，两个短整数各至多有 $O(1+N/[g,v])$ 个。平方后用 $(1+y)^2\le2+2y^2$。常数项总计至多为 $O_\varepsilon(KGN^{1+\varepsilon})$，余下由 $\sum_{v\ge B,(v,g)=b}(v/b)^{-2}\ll b/B$ 得

$$
O_\varepsilon\!\left(N^\varepsilon\left(KGN+\frac{KN^2}{GB}\right)\right).
\tag{7}
$$

取 $B=N^{1/4}$ 得 $O_\varepsilon(N^{187/100+\varepsilon})$。这包括 $(q,q')\ge N^{1/4}$ 和两组共享一个平衡因子的项。若 $(d,d')\ge GB$，按两长除数的共同倍数条件先数 $d,d'$，每个 $g$ 上至多为 $O_\varepsilon(D_0^2/(g\,GB)\cdot N^\varepsilon)$ 对，再按模 $d,d'$ 数短整数，得到 $O_\varepsilon(KN^2/(GB)\cdot N^\varepsilon)$。同量级的上界也适用于 $k\ge B$，只需在固定 $h,g,k$ 的绝对平方界上使用 $\sum_{k\ge B}k^{-2}\ll B^{-1}$。

步长平均在 (5) 中可精确看出作用。$j_0$ 为奇数，令 $\pi_j(y)$ 是 $\mathcal R$ 在模 $j$ 下的概率质量。若只保留兼容指标，两个步长的带符号平均恰为

$$
\sum_{r,r'}\sigma_r\sigma_{r'}\mathbf1_{j\mid r-r'}
=1-2\pi_j(0)+\sum_{y\bmod j}\pi_j(y)^2 .
$$

对 $j=1$ 这个因子为零。对奇数 $1<j\le H_*$，它是 $1-1/j+O(H_*^{-1})$。当 $j>2H_*$ 时，只有同一个非零步长能匹配，值为 $1+|\mathcal R|^{-1}$。这只是兼容条件的局部因子，真正的 CRT 落点及长权还参与求和。

## 小公因子区间的零频密度

以下单独考察平方展开中 $b_0=(d,d')\le B_0=N^{9/100}$、$(q,q',b_0)=1$、$|w|\le N^{6/25}$ 的域。对固定 $d,d',q,q',c,c',r,r'$，定义

$$
\mathcal H_{d,d'}(m,m')=
\int_{\mathbb R}\omega(h/K)
\mathbf1_{(Mh+sm)/d\in I_T}
\mathbf1_{(Mh+sm')/d'\in I_T}\,dh .
$$

若 (4) 相容，$h$ 的零频密度项为 $\mathcal H_{d,d'}(m,m')/[d,d']$，其余定义为离散采样减这个积分密度。这里从原平方和保留两个长权以及所有 $q,q'$ 系数。

**先固定积分窗口。** 把 $\mathcal H_{d,d'}(m,m')$ 换成 $\mathcal H_{d,d'}(x,x')$。两个 $h$ 区间的端点变动 $O(D_0/M)$，故积分变动也为 $O(D_0/M)$。设 $b'=(q',b_0)$。由 $(q,q',b_0)=1$，兼容的 $c$ 被限制在模 $b'$ 的一个类内。对每个这样的 $c$，$c'$ 又在模 $b_0/b'$ 的一个类内。两步的取值对数合计为 $O(C^2/b_0)$，因为 $b_0\ll C$。乘 $[d,d']^{-1}=b_0/(dd')$，再对各参数加总，窗口替换误差至多为

$$
O_\varepsilon\left(N^{53/25+\varepsilon}\frac{D_0}{M K}\right)
=O_\varepsilon(N^{44/25+\varepsilon}).
$$

这里可用 $\sum_{g,k}\#\{d,d'\asymp D_0:gk\mid d,d'\}\ll D_0^2/G$。

**再用连续密度替换两条进程。** 对固定 $c$，沿 $c'$ 的兼容进程，把和换成在整个 $c'$ 区间上积分并乘 $b'/b_0$。误差为 $O(K)$。具体地，抽出相位 $\mathrm e(-w q'c'/N)$ 后，幅值上界和总变差均为 $O(K)$。$\mathcal H_{d,d'}(x,x')$ 对 $x'$ 的 Lipschitz 常数为 $O(1/M)$，因为相应 $h$ 区间的两个端点以这个速度平移。平滑短窗在 $c'$ 区间上也有一致总变差。相位在进程的步进至多为 $|w|q'b_0/N=o(1)$，指数上界是 $6/25+2/3+9/100-1=-1/300$。在任意区间内，等距点上的 $\mathrm e(\theta y)$ 求和减对应积分为 $O(1)$，由几何级数与 $(\mathrm e(\theta)-1)^{-1}-(2\pi i\theta)^{-1}=O(1)$ 得出，任意端点只产生 $O(1)$ 的误差。分部求和给出上述 $O(K)$，对这里的 $w$ 一致。

第一步在每组 $d,d',q,q'$ 上合计损失 $O(K C)/[d,d']$。对 $c$ 作同样替换，进程步长为 $b'$，相位步进至多为 $|w|q b_0/N=o(1)$。已积分的 $c'$ 区间把幅值及总变差至多放大 $O(Cb'/b_0)$，故第二步也在 $O(K C)/[d,d']$ 内。双积分的密度因子为 $(b'/b_0)/b'=1/b_0$。两步误差加总后是

$$
O_\varepsilon\left(N^{53/25+\varepsilon}\frac{B_0}{C}\right)
=O_\varepsilon(N^{563/300+\varepsilon}).
$$

**对余下连续项使用两次步长差。** 积分密度已经与兼容类的位置无关，$\mathcal H_{d,d'}(x,x')$ 也与 $r,r'$ 无关。抽出 $\mathrm e(w x/N)$ 后，差分短窗在短坐标中的 $C^1$ 范数至多为 $O(\min(1,(1+|w|)D_0/N))$。这由 $\sum_r\sigma_r=0$ 及 $f$ 的前两阶导数界给出。将 $\mathcal H_{d,d'}$ 的 $h$ 积分放回外层，则对固定 $h$，两侧各在一个区间上积分。按 $c$ 或 $c'$ 作分部积分，每侧的相位给出 $O((1+|w|)^{-1})$，所以差分窗的单侧积分至多为 $O(C D_0/N)$。由 $N^{53/25+\varepsilon}$ 的密度总量，连续项至多为 $O_\varepsilon(N^{45/25+\varepsilon})$。综上，这个域的零频密度小于目标幂次，界为 $O_\varepsilon(N^{47/25-1/300+\varepsilon})$。

短整数的单位条件可全程保留。先取与 $A=30030$ 互素的 $q,q'$，再将 $c,c'$ 分到模 $A$ 的单位类。因 $(b_0,A)=1$，两条进程的步长各扩大 $A$，相位步进仍为 $o(1)$。对固定数目的单位类求和后，双积分密度多出 $(\varphi(A)/A)^2$，其余界保持。

若 $j=(q,q',b_0)>1$，相同的双进程替换给出 $j\mathbf1_{j\mid r-r'}/b_0$ 的密度，另乘同一个单位条件因子。这时仍有步长的兼容筛选，两次平均需带上这个局部权。

这个零频结论直接用于上述整个指定域。其余碰撞区域的绝对界独立成立，可以按所用的分块分别调用。

## 剩余估计

关键余项是对远离对角、共同因子较小的不同 $q,q'$，在 $h$ 的实际 CRT 类中取样后减去零频密度，并乘 $\sigma_r\sigma_{r'}\alpha(q)\overline{\alpha(q')}\mu(d)\mu(d')$ 的相关。模 $[d,d']$ 的周期远长于采样窗口，逐组最多一个 $h$，所以零频密度的节省还需与非零频率的控制结合。较大 $b_0$ 和 $j>1$ 的密度也需另行处理。完整的 $E_\sigma\ll N^{47/25-\eta}$ 仍未证出，以上推导尚未形式化为 Lean。

同一小公因子既约区间内，低非零频率可用两个长除数的逆元平均剔除。两侧短相位同时退化的部分高频也已有幂节省。[非零 CRT 频率](S-FOUR-PRIME-BALANCED-NONZERO.md)
