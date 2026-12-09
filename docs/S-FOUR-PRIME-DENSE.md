# 固定距离四素数误差的稠密平均

沿用第二个 bump、$K_N=\lfloor N^{1/5}\rfloor$、$L_N=\max(9,\lceil K_N/2\rceil)$ 和 [固定距离计数误差](S-SAMPLE-DISTANCE-ERROR.md)。以下在 Dirichlet GRH 下对 $M\le N\le2M$ 的所有偶数取平均。任一固定采样距离段的移位对角上，每种符号的实际四素数计数减去奇异级数主项，其加权误差的**绝对值**平均为 $O_{f,\varepsilon}(M^{-1/200+\varepsilon})$。每个固定移位滞后段也有同样的平均界，施加四种符号的带符号总和后成立。计数只需用四个互异的普通素数。

例如对每个固定距离段和指定的移位收缩，误差超过 $M^{-1/800}$ 的偶数模数至多 $O_f(M^{1-1/400})$，由取 $\varepsilon=1/800$ 后的 Markov 不等式得到。原倍增族 $N=30030\cdot2^j$ 的逐点衰减仍待证明。

## 调制二素数差的均方

写 $K_0=M^{1/5}$、$X=MK_0$、$P=\lfloor M^{21/100}\rfloor$，并令 $e(u)=e^{2\pi i u}$。对整数 $|v|\le P$，以 $g(x)=f(x)e(vNx/M)$ 代入 [中心化分支](S-CENTERED-BRANCHES.md)，记测试值为 $E_{s,v}(N,h)$。则

$$
\frac1M\sum_{\substack{M\le N\le2M\\2\mid N}}\sum_{L_N\le h<2K_N}|E_{s,v}(N,h)|^2
\ll_{f,\varepsilon} K_0 M^{-21/100+\varepsilon},\qquad s=\pm1,
\tag{1}
$$

常数对这批调制一致。关键是 GRH 提供对光滑扭曲素数和的平方根调制界。对 $b\in C_c^\infty((0,\infty))$、$(a,q)=1$ 和 $q,Y,1+|Y\xi|\le M^{O(1)}$，

$$
\sum_n\Lambda(n)b(n/Y)e\bigl((a/q+\xi)n\bigr)
=\frac{\mu(q)}{\varphi(q)}I_Y(\xi)
+O_b\bigl(\sqrt{qY}(1+Y|\xi|)^{1/2}(\log(2M))^C\bigr),
\quad I_Y(\xi)=Y\int b(u)e(Y\xi u)\,du.
\tag{2}
$$

为得 (2)，在模 $q$ 的单位群上展开加性字符，系数的 $\ell^1$ 范数由 Parseval 至多为 $\sqrt{\varphi(q)}$，主字符的系数为 $\mu(q)/\varphi(q)$。不与 $q$ 互素的项只包含基素数整除 $q$ 的素数幂，贡献 $O_b(\log(2q)\log(2Y))$。

对每个乘法字符应用光滑显式公式。GRH 下，非平凡零点 $1/2+i\gamma$ 的积分因子为

$$
\sqrt Y\,Y^{i\gamma}\int b(u)u^{-1/2}e\bigl(Y\xi u+\gamma\log(u)/(2\pi)\bigr)\,du.
$$

令 $B=1+Y|\xi|$。若 $|\gamma|\asymp B$，相位二阶导在支撑上具有大小 $\asymp B$，积分为 $O_b(B^{-1/2})$。若 $|\gamma|$ 小于 $B$ 的适当固定倍数且 $Y|\xi|\ge1$，用一阶非驻相估计；若 $|\gamma|$ 大于 $B$ 的充分大固定倍数，用两次分部积分得 $O_b((1+|\gamma|)^{-2})$。$B$ 有界时直接处理有限高度的零点。结合 $O((T+1)\log(2q(T+2)))$ 的零点计数，零点和为 $O_b(\sqrt Y\sqrt B\,(\log(2M))^C)$。平凡零点项和降导子时去掉的素数幂也在这个界内。标准显式公式按 [先前的字符估计](S-MOVING-BAND.md#dirichlet-grh-下的统一上界) 的口径使用。非驻相和二阶导估计只用固定阶数的光滑范数，因此对下面的权重族一致。

对 $\eta\in[1,2]$ 设 $b_\eta(u)=f(u/\eta)$，取长变量窗口 $W$ 在 $[1/4,6]$ 上为 1、支撑于 $(0,\infty)$ 内的一个固定紧区间。令

$$
A_{\eta,v}(\alpha)=\sum_m\Lambda(m)b_\eta(m/M)e((\alpha+v/M)m),\qquad
B_X(\alpha)=\sum_n\Lambda(n) W(n/X)e(\alpha n).
$$

对 $n\in[X/3,5X]$，$B_X(\alpha)A_{\eta,v}(-s\alpha)$ 的第 $n$ 个 Fourier 系数正是未施加 $(m,N)=1$ 的二素数和。因为 $W$ 在全部 $n+sm$ 的范围上取值 1，连续主项为 $M\int b_\eta(u)e(vu)\,du$ 乘以奇异级数。

取所有 $q\le P$ 处的主弧 $|\alpha-a/q|\le4P/M$。由 $P^3/M=o(1)$，这些弧互不交叠。弧外，$-s\alpha+v/M$ 的 Dirichlet 逼近可取 $P<q\ll M/P$，否则 $\alpha$ 已在主弧内。Vaughan 的素数指数和估计在这里给出 $(M q^{-1/2}+M^{4/5}+M^{1/2}q^{1/2})(\log(2M))^C$，经分部求和得到 $|A_{\eta,v}(-s\alpha)|\ll_f M P^{-1/2}(\log(2M))^C$。由 Bessel 不等式和 $\int|B_X|^2\ll X\log(2M)$，次弧的系数平方和为 $O_f(M^2X P^{-1}(\log(2M))^C)$。[Vaughan 估计的参考文献](../experiments/fixed_window_scan/README_BUMP2_CIRCLE_METHOD.md)

主弧上用 (2)。短和、长和的误差平方分别至多为 $O_f(qMP(\log(2M))^C)$ 和 $O(qXK_0P(\log(2M))^C)$。主要积分的平方积分分别为 $O_f(M)$、$O(X)$，包括调制后的平移情形。将每个 $(a,q)$ 的积分求和，再除以 $M^2X$，得到以下三类误差界，省略固定次幂的对数因子。

| 乘积中的误差 | 归一化平方和上界 |
| --- | --- |
| 短和误差乘长和主项 | $P^2/M$ |
| 长和误差乘短和主项 | $K_0P^2/M$ |
| 两个误差相乘 | $K_0P^7/M^2$ |

前两行用 $\sum_{q\le P}q/\varphi(q)\ll P\log(2P)$。最后一行仅用弧长 $O(P/M)$ 和 $\sum_{q\le P}\varphi(q)q^2\ll P^4$。三项都是 $O(M^{-21/100})$。

在主项乘主项的积分中，可把局部差 $\beta=\alpha-a/q$ 的积分延伸到整条实轴。长窗口的 Fourier 变换在 $X|\beta|\gg K_0$ 时任意幂衰减，短窗口积分一致 $O_f(M)$，故截断误差任意幂小。整轴积分按 $W=1$ 的条件给出上述连续主权重，乘以截断奇异级数 $\sum_{q\le P}\mu^2(q)c_q(n)/\varphi(q)^2$。对 $n\asymp X$，用任意 $0<\gamma<1$ 的 Rankin 界，绝对尾和至多为

$$
P^{-\gamma}\prod_{p\nmid n}(1+p^\gamma/(p-1)^2)\prod_{p\mid n}(1+p^\gamma/(p-1))
\ll_{\gamma,\varepsilon}P^{-\gamma}n^\varepsilon.
$$

例如取 $\gamma=3/4$，尾和平方的贡献小于次弧界。因此减去完整主项后的系数平方和为 $O_f(M^2X P^{-1}(\log(2M))^C)$，其中任意 $M^\varepsilon$ 可吸收所用的数论尾项和对数。对 $\partial_\eta b_\eta$ 有同一界；调制 $v/M$ 与 $\eta$ 无关，所以求导不会增加调制因子。

对每个 $n$ 用一维 Sobolev 不等式取 $\eta\in[1,2]$ 上的上确界。用 $n=hN$ 后，每个 $n$ 的重数至多为除数函数 $\tau(n)\ll_\varepsilon n^\varepsilon$。删去 $(m,N)>1$ 的项每个系数只损失 $O_f((\log(2M))^3)$。最后除以 $N\mathfrak S(N)$，再以 $1/M$ 取平均，得到 (1)。这些平均界不支持任意指定的单个 $N$，特别是重数上界用到在一段连续模数上收集 $n=hN$。

## 由二素数均方得到硬距离段

在 $u=m/M$ 坐标中，距离段的核为偶的周期指示函数 $H_\eta(u-u')=\mathbf 1_{|u-u'|/\eta\in I}$，这里在 $[-1/2,1/2]$ 内取代表，实际支撑远离回绕处。令 $\delta=M^{-41/200}$，用非负、归一化的 Jackson 型核将指示函数卷积成次数至多 $P$ 的三角多项式。可以取归一化后的 $(\sin(\pi n u)/(n\sin(\pi u)))^{64}$，其中 $n=\lfloor P/32\rfloor$。其距离零超过 $\delta$ 的质量为 $O((n\delta)^{-63})$，因为未归一化的积分 $\asymp n^{-1}$，尾部通过 $|\sin\pi u|\gg|u|$ 直接积分。平滑核 Fourier 系数的绝对值统一为 $O((1+|v|)^{-1})$，由指示函数的总变差和卷积核积分为 1 得到。

离开边界 $\delta$ 的范围，平滑误差至多等于该尾质量。各符号对的绝对质量在移动带求和后为 $O_f(K_0)$，由两个分支的上界筛。边界范围内沿用 [窄距离带的四维筛界](S-SAMPLE-DISTANCE.md#无条件可删除的窄距离带)，上界为 $O_f(K_0(\delta+M^{-1})(\log\log(3M))^C)$。重复采样项可单独删去，误差 $O_f(K_0 M^{-1}(\log(2M))^4)$。所以用平滑核代替硬距离段，两个类型的加权收缩误差均为 $O_{f,\varepsilon}(M^{-1/200+\varepsilon})$。

平滑后的第 $v$ 项是两个中心化测试值 $E_{s,v}(N,h)E_{t,-v}(N,l)$ 的加权和。移位权重 $w_l\sqrt{hl}\ll K_0^{-1}$。对任一滞后段，先用 $\sum_{h,l}|A_h B_l|\le C K_0(\sum_h|A_h|^2+\sum_l|B_l|^2)$；对角更直接用 Cauchy–Schwarz。再由 (1)，并对 Fourier 系数求和，得到稠密平均 $O_{f,\varepsilon}(M^{-1/100+\varepsilon})$。加上边界误差即得本笔记所述的幂节省。

这是中心化四种符号项的界。移位对角的实际计数误差还需加回 [混合误差](S-SAMPLE-DISTANCE-ERROR.md)，其界为 $O_f(K_0^{-1/2}(\log(2M))^{7/2})$，故同一幂节省适用于各单独符号组。滞后段的四符号总和中，混合项精确相消。最后，[距离主项匹配和真素数幂的删除](S-SAMPLE-DISTANCE-ERROR.md#剩余的四素数误差) 容许换成四个互异普通素数，减去奇异级数主项。

要把这一结论放回原倍增族，需要把 Bessel 对所有 $n$ 的平方和限制到稀疏的 $n=hN_j$，同时保住所需的节省。一个充分条件是对 $|v|\le P$ 和两种符号一致地证明 $\sum_{L_{N_j}\le h<2K_{N_j}}|E_{s,v}(N_j,h)|^2=o(1/\log P)$。此时同样的平滑核收缩给出两个固定滞后段趋零。本笔记的稠密平均仍容许这条指定子序列全落入例外集合。证明尚未形式化为 Lean。

在原倍增族上，缩并有理频率后可直接给一部分主弧误差取得幂节省。余下的取样估计归结为高阶 $2$-幂平移的相关。[稀疏主弧估计和精确取样公式](S-FOUR-PRIME-SPARSE.md)
