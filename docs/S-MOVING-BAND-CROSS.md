# 移动带均方的跨移位交叉项

固定第二个 bump $f$ 和 $K=\lfloor N^{1/5}\rfloor$，沿用 [移动带](S-MOVING-BAND.md) 的带符号素数对差 $D_{N,h}$。设 $a_h=\sqrt h\,D_{N,h}$，$A_k=\sum_{9\le h\le k}a_h$，并定义

$$
w_h=\frac1K\sum_{\max(K,h)\le k<2K}\frac1{k^2}.
$$

展开有限和得到

$$
M_A=\frac1K\sum_{K\le k<2K}\frac{A_k^2}{k^2}=V+C,
\qquad V=\sum_{h=9}^{2K-1}w_h a_h^2,
\qquad C=2\sum_{9\le h<l<2K}w_l a_h a_l.
$$

同一恒等式可以用 $b_h=F_h-F_{h-1}$ 代替 $a_h$，从而拆解原始累计源在第八个移位之后的部分 $F_k-F_8$。交叉项 $C$ 带符号，负值会抵消对角项。计算时既用累积式计算 $M_A$，也独立收缩 $V+C$，再取区间交集。[区间数据与复跑脚本](../experiments/fixed_window_scan/README_BUMP2_SHIFT_CROSS.md)

## 无条件的对角界与滞后相关归约

对 $h<2K$，用 [上界筛](S-MOVING-BAND.md#先去掉能证明衰减的项) 得 $|D_{N,h}|\ll_f E(h)$，其中 $E(h)=\prod_{p\mid h,\ p>2}(1+1/(p-2))$。对每个固定 $s>0$，展开 $E(h)^s$ 为平方自由因子之和，得到

$$
\sum_{h\le T} E(h)^s\le T\prod_{p>2}\left(1+\frac{(1+1/(p-2))^s-1}{p}\right)\ll_s T .
$$

由 $w_h\le K^{-2}$ 可知 $0\le V\ll_f1$。还能精确刻画对角项的衰减条件。令 $U=K^{-1}\sum_{9\le h<2K}|D_{N,h}|^2$，则 $V\ll U$。对固定 $0<\eta<1/2$，在 $\eta K\le h\le(2-\eta)K$ 内，$hw_h\gg\eta^2/K$。其余至多 $2\eta K+O(1)$ 个指标的 $U$ 贡献用四阶矩界及 Cauchy–Schwarz 控制为 $O_f(\sqrt{\eta+1/K})$。因此在任意趋于无穷的偶数子序列上，$V\to0$ 当且仅当 $U\to0$。

令 $G_\ell(u)=\sum_{9\le h\le u}D_{N,h}D_{N,h+\ell}$，其中 $9\le u<2K-\ell$。跨移位项的精确滞后分解以及无条件上界为

$$
C=2\sum_{\ell\ge1}\sum_{9\le h<2K-\ell}
 w_{h+\ell}\sqrt{h(h+\ell)}\,D_{N,h}D_{N,h+\ell},
\qquad
|C|\ll\frac1K\sum_{\ell=1}^{2K-10}\max_{9\le u<2K-\ell}|G_\ell(u)|.
$$

权重 $w_{h+\ell}$ 单调下降且至多 $K^{-2}$，$\sqrt{h(h+\ell)}$ 单调上升且至多 $2K$，所以两者乘积的边界值和总变差均为 $O(K^{-1})$。分部求和即得上界。同一论证适用于任意选定的滞后集合。仅用二阶矩的筛界，每个 $G_\ell$ 为 $O_f(K)$，得到 $|C|\ll_f K$。若能证明上述最大部分和在所有滞后的总和为 $o(K)$，则 $C=o(1)$。若再有 $U=o(1)$，便推出 $M_A\to0$。这两个条件是充分条件，$V$ 与 $C$ 也可能在各自有量时相消。

## GRH 下的整体界和可剔除范围

在 Dirichlet GRH 下，[奇字符均方估计](S-MOVING-BAND.md#dirichlet-grh-下的统一上界) 通过前缀近似给出 $M_A\ll_f(\log N)^3$。结合 $V=O_f(1)$ 和 $M_A\ge0$，得到统一的单侧界

$$
-O_f(1)\le C\le O_f((\log N)^3).
$$

可进一步剔除一部分交叉项。设 $9\le H<K$，令 $C_{>H}$ 保留两指标均大于 $H$ 的项。从 [奇字符精确前缀](S-OUTER-GAPS.md#用奇字符控制极远输入) 出发，固定 bump 使字符 Parseval 给出 $O_f(N\log N)$ 的平方平均。用逐点 GRH 界以及 $F_h=\sum_{l\le h}a_l+O_f(\sqrt h)$，得到

$$
\left|B_H\right|=\left|\sum_{9\le h\le H}a_h\right|\ll_f H(\log N)^{5/2}.
$$

在所有 $k\ge K$ 上删除这段，相当于从 $A_k$ 减去同一个 $B_H$。用上面的 $M_A$ 界，平方均值改变至多

$$
O_f\left(\frac HK(\log N)^4+\frac{H^2}{K^2}(\log N)^5\right).
$$

被删对角项至多 $O_f((H/K)^2)$，所以同一界也适用于 $|C-C_{>H}|$。例如 $H=\lfloor K/(\log N)^5\rfloor$ 时，被删的全部交叉项为 $O_f(1/\log N)$。这对所有充分大的偶数一致成立，余下的大移位相关仍待估计。

连续模型和根号权重的修正也可以传递这一结论。逐移位有 $b_h-a_h=O_f(E(h)/\sqrt h)$。根据 $w_h\le K^{-2}$ 和 $E(h)^2$ 的平均界，两种对角项相差 $O_f(K^{-1})$。两种累计量的均方根相差 $O_f(K^{-1/2})$，于是 GRH 下两种交叉项相差 $O_f(K^{-1/2}(\log N)^{3/2})$。现有统一界还不能推出全交叉项或移动带均方趋零。这些推导尚未形式化为 Lean。

分滞后后，Dirichlet GRH 还能统一去掉每段的模型修正，并逐段删除与较小移位相接的部分。[大移位分滞后的证书与估计](S-MOVING-BAND-LAGS.md)
