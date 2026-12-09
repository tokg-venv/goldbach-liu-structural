# 大移位的分滞后估计

固定第二个 bump 和 $K=\lfloor N^{1/5}\rfloor$。沿用 [跨移位分解](S-MOVING-BAND-CROSS.md) 的 $a_h=\sqrt h\,D_{N,h}$ 与 $w_h=K^{-1}\sum_{\max(K,h)\le k<2K}k^{-2}$。对整数截断 $L\ge9$ 和固定的半开区间 $I=[\alpha,\beta)\subset[0,2]$，令

$$
C_I(L)=2\sum_{L\le h<l<2K,\ (l-h)/K\in I}w_l a_h a_l,
\qquad V(L)=\sum_{L\le h<2K}w_h a_h^2.
$$

实验用 $L=\max(9,\lceil K/2\rceil)$，并另存其余配对。下面的界分别适用于每个固定滞后段。[区间证书](../experiments/fixed_window_scan/README_BUMP2_LAG_BANDS.md)

## 每个滞后段的模型修正都趋零

在 Dirichlet GRH 下，记 $\lambda=\log(2N)$。固定 bump 使字符 Parseval 的平方平均为 $O_f(N\log N)$。沿用 [奇字符的逐点前缀估计](S-OUTER-GAPS.md#用奇字符控制极远输入) 和 [根号权重近似](S-MOVING-BAND.md#先去掉能证明衰减的项)，得到

$$
\left|\sum_{9\le h\le t} a_h\right|\ll_f t\lambda^{5/2}\qquad (9\le t\le2K).
\tag{1}
$$

因此在 $[9,2K)$ 的任意子区间上，未加权的 $a_h$ 之和为 $O_f(K\lambda^{5/2})$。因 $w_h$ 单调下降且至多 $K^{-2}$，分部求和给出加权和 $O_f(K^{-1}\lambda^{5/2})$。

设 $b_h=F_h-F_{h-1}$ 是原始累计源的增量，$e_h=b_h-a_h$。逐移位的误差界 $|e_h|\ll_f E(h)/\sqrt h$ 给出 $\sum_{h<2K}|e_h|\ll_f\sqrt K$。展开 $b_hb_l-a_ha_l$。含 $e_l a_h$ 的项，对固定 $l$，内层 $h$ 构成一个区间，用未加权前缀界。含 $e_ha_l$ 的项，对固定 $h$，内层 $l$ 也构成一个区间，用加权前缀界。含 $e_he_l$ 的项直接用 $w_l\le K^{-2}$。因此

$$
|C_I^{\mathrm{res}}(L)-C_I(L)|\ll_f K^{-1/2}\lambda^{5/2}.
\tag{2}
$$

这个界对截断 $L$ 和滞后区间端点一致。它将每个滞后段的衰减问题归约为纯算术交叉项。

## 接触较小移位的配对可以逐段剔除

对任意固定 $0<\varepsilon<3/4$，在每个固定宽度的滞后段内，所有至少一个指标不超过 $H=\lfloor K^{3/4-\varepsilon}\rfloor$ 的配对合计为 $o(1)$，仍以 Dirichlet GRH 为条件。

先建立一个无条件的短区间界。令 $E(n)=\prod_{p\mid n,\ p>2}(1+(p-2)^{-1})$。把它展开为平方自由因子的非负和。在 $[1,2K]$ 内任意整数区间 $J$ 中，倍数数目至多为 $|J|/d+1$。其中 $|J|/d$ 部分的 Euler 乘积收敛，误差部分至多为 $\prod_{2<p\le2K}(1+(p-2)^{-1})\ll\log(2K)$，由 Mertens 乘积公式得出。因此 $\sum_{l\in J}E(l)\ll |J|+\log(2K)$。

将整数滞后写成 $d_-\le l-h<d_+$。对 $l>H$，允许的 $h$ 是 $[9,H]$ 与 $[l-d_++1,l-d_-]$ 的交集。若交集包含整个 $[9,H]$，内层和为常数 $B_H=\sum_{9\le h\le H}a_h$，外层 $l$ 构成一个区间。用 (1) 和 $w_l$ 的分部求和界，这部分至多为 $O_f((H/K)\lambda^5)$。

若交集非空但不完整，$l$ 必须落在两处边界区间之一，各区间的长度至多 $H$。内层和由 (1) 控制为 $O_f(H\lambda^{5/2})$。外层在这些区间上有 $|a_l|\ll_f\sqrt K E(l)$。短区间界与 $w_l\le K^{-2}$ 给出总贡献 $O_f(H(H+\log(2K))K^{-3/2}\lambda^{5/2})$。

最后，两个指标均不超过 $H$ 的配对只有在从零起的固定滞后段内出现，此时所有这类配对都落在该段。此处 $w_l$ 为常数，该交叉和等于这个常数乘以 $B_H^2-\sum_{9\le h\le H}a_h^2$，其绝对值为 $O_f((H/K)^2\lambda^5)$。合在一起，对每个固定宽度的区间 $I$ 有

$$
|C_I(9)-C_I(H+1)|\ll_f
 \frac{H}{K}\lambda^5+\frac{H(H+\log(2K))}{K^{3/2}}\lambda^{5/2}
\qquad (H=o(K)).
\tag{3}
$$

取所述 $H$ 后右侧趋零。这个渐近删除范围小于实验用的 $K/2$，所以 (3) 不消去实验中 $h<K/2$ 的整个部分。

## 每个硬截断滞后段的统一上界

在 GRH 下，[字符均方界](S-MOVING-BAND.md#dirichlet-grh-下的统一上界) 对任一 $[T,2T]$ 与 $T\le 2K$ 给出 $\int_T^{2T}|F(t)|^2\,dt\ll_f T^3\lambda^3$。在空隙上取样并对 $T$ 作二进求和，再用 $F_m=A_m+O_f(\sqrt m+1)$，其中 $A_m=\sum_{9\le h\le m}a_h$，得到 $\sum_{9\le m\le2K}|A_m|^2\ll_f K^3\lambda^3$。

令 $1\le d_-<d_+$ 为该段的整数滞后端点。对固定 $l\ge L+d_-$，其内层 $a_h$ 之和为 $A_{l-d_-}-A_{l-d_+}$，其中 $l-d_+<L$ 时第二项改为 $A_{L-1}$。两个随 $l$ 移动的项，用 $\sum_l w_l a_l^2=V(L)$、$w_l\le K^{-2}$ 和前缀平方和作 Cauchy–Schwarz。常数项 $A_{L-1}$ 只乘在一个连续区间的 $w_l a_l$ 上，用 (1) 与分部求和。于是每个滞后段满足

$$
|C_I(L)|\ll_f \sqrt{K V(L)}\,\lambda^{3/2}+\lambda^5.
$$

因 $V(L)\ll_f1$ 且 $K$ 是 $N$ 的幂次尺度，这给出 $O_f(\sqrt K\,\lambda^{3/2})$，强于直接筛界的 $O_f(K)$。这个界仍不能推出固定滞后段衰减。

## 固定大移位区间仍需的估计

令 $L=\max(9,\lceil K/2\rceil)$ 和 $U_L=K^{-1}\sum_{L\le h<2K}|D_{N,h}|^2$。无条件有 $V(L)\ll_f1$，且 $V(L)\to0$ 等价于 $U_L\to0$。定量地，$V(L)\ll U_L$。对固定 $0<\eta<1/2$ 及 $L\le h\le(2-\eta)K$，有 $h w_h\gg\eta/K$。剩余至多 $\eta K+O(1)$ 个指标用四阶筛界 $\sum|D_{N,h}|^4\ll_f K$，得到

$$
 U_L\ll_f \eta^{-1}V(L)+\sqrt{\eta+1/K}.
$$

对角项最右侧 $h>(2-\eta)K$ 的贡献还可用 $w_h\ll\eta K^{-2}$ 控制为 $O_f(\eta\sqrt{\eta+1/K})$。

对任一固定滞后段，令 $G_\ell^L(t)=\sum_{L\le h\le t}D_{N,h}D_{N,h+\ell}$，只取 $t<2K-\ell$。由 $w_{h+\ell}\sqrt{h(h+\ell)}$ 的总变差界，

$$
|C_I(L)|\ll\frac1K\sum_{\ell/K\in I,\ 1\le\ell<2K-L}\max_t|G_\ell^L(t)|.
\tag{4}
$$

所以证明这些部分相关的总和为 $o(K)$，会使对应滞后段趋零。单有对角项趋零仍不够。例如取 $D_{N,h}=K^{-1/2}$ 于 $K/2\le h\le K$，其余为零。此时对角项为 $O(K^{-1})$，而 $[1/8,1/4)$ 包含 $\asymp K^2$ 个同号配对，每个的加权贡献 $\asymp K^{-2}$。因此余下的难点是较大指标上素数对差的跨移位相关，以及 $U_L$ 的衰减。两者都尚未证出。这些推导尚未形式化为 Lean。

从素数相关的角度，写 $P_{h,s}=\sum_{(m,N)=1}\Lambda(m)f(m/N)\Lambda(hN+sm)$。展开 $D_{N,h}D_{N,l}$ 后，局部主项在四种符号中一致。逐素数将 $m$ 换为 $-m$ 会交换同一分支的符号，同时保持互素筛选与局部禁类数。$m'$ 独立作同样替换，此论证也适用于 $h=l$。各分支的连续主权重同为 $\int f$。因此把每个 $P_{h,s}P_{l,t}$ 减去 $N^2\mathfrak S(hN)\mathfrak S(lN)(\int f)^2$ 后再作带符号求和，恰好得到 $N^2\mathfrak S(N)^2 D_{N,h}D_{N,l}$。这把 (4) 的缺口写成了四个 von Mangoldt 因子在稀疏移位族上的带符号误差。控制逐对的主项之外还需要这些误差的部分和界。

将正负两支先各自中心化后，Dirichlet GRH 给出两个分支的一阶平均衰减。对角和两个短滞后段的四项已分别认证。[中心化分支](S-CENTERED-BRANCHES.md)
