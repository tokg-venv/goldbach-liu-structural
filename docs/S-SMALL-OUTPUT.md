# 原 Hardy 算子的小坐标输出估计

令 $T_N$ 为原始 Li–Liu 剩余算子，$\alpha=1/\log N$，$\beta=1/8$。在角频率 $\tau$ 上令 $u=e^{-\tau}/N$，以 $P_I$ 表示乘以 $\mathbf{1}_{u\in I}$ 的 Hardy 正交投影。负频检验的输入投影是 $Q=P_{[1/2,\infty)}$。对所有充分大的偶数 $N$，一致地有

$$
\boxed{
\frac{\|P_{(0,\rho]} T_N P_{[1/2,B]}\|}{\mathfrak S(N)}
\ll \sqrt{B}\left(\sqrt{\rho}+N^{-1/4}(\log N)^2\right),
\qquad \frac12<B\le N,\quad 0<\rho\le\frac18 .
}
$$

这是经典证明笔记。它使用项目已有的原算子矩阵元恒等式及其固定依赖，新的估计只使用初等能量界和上界筛。对固定 $B$，先取 $N\to\infty$，再取 $\rho\downarrow0$，这一整块的归一化范数趋于零。也容许随 $N$ 扩大输入范围，只要 $B\rho\to0$ 且 $B=o(N^{1/2}/(\log N)^4)$。

## 从分离窗口到任意 Hardy 向量

令 $w(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}$。每个物理窗口 $f$ 的 Riesz 向量 $v_f$ 在 $u$ 坐标中由 $d_f=(f/\sqrt u)'$ 给出，其角频率密度和范数为

$$
v_f(-\log(Nu))=-\frac{u^2 d_f(u)}{\sqrt{2\pi}\,w(-\log(Nu))},\qquad
\|v_f\|^2=\frac1{2\pi}\int_0^\infty W_N(u)|d_f(u)|^2\,du,
\qquad W_N(u)=\frac{u^3}{(Nu)^{-2\alpha}+(Nu)^{-2\beta}} .
$$

同一换元把所有 Hardy 密度等距地写成带上述能量范数的 $d$，并保持各段支撑。任意紧支撑光滑 $d$ 可以恰好写成 $(f/\sqrt u)'$ 的条件是 $\int d=0$。公式见 [`riesz_weighted_norm_eq_energy`](../lean/paper/src/RieszDirichletEnergy.lean#L13)。

**输出。** 固定 $N,\rho$。在 $L^2(W_N\,du)$ 中，先用 $(0,\rho)$ 内的光滑紧支撑 $d$ 逼近任意输出向量。取积分为 $1$ 的光滑函数 $b_\delta$，由固定 bump 缩放到 $(\delta,2\delta)$，且 $2\delta<\rho$。因为 $W_N(u)\le N^{2\beta}u^{3+2\beta}$，有

$$
\int W_N|b_\delta|^2\ll N^{2\beta}\delta^{2+2\beta}.
$$

从 $d$ 减去 $b_\delta\int d$ 后，能量扰动随 $\delta\downarrow0$ 消失，且新导数的原函数给出 $(0,\rho)$ 内的光滑紧支撑 $f/\sqrt u$。因此这类 $v_f$ 稠密于所需输出空间。

**输入。** 先用 $(1/2,B)$ 内的光滑紧支撑导数 $\zeta$ 代表稠密的输入向量 $v$。取积分为 $1$、支撑在 $(1/4,3/8)$ 的固定光滑函数 $\chi$。令 $d_g=\zeta-\chi\int\zeta$，得到分离的紧支撑窗口 $g$。差向量 $v_g-v$ 和 $v_f$ 都在 $u\le1/2$。由 [`original_residual_compression_zero_on_half_line`](../lean/paper/src/LiLiuOneSided.lean#L107)，它们的 $T_N$ 配对为零。于是 $\langle T_N v,v_f\rangle=\langle T_N v_g,v_f\rangle$。

以下只在 $y=k\pm u\ge7/8$ 处求值 $g$。在那里

$$
g(y)=-\sqrt y\int_y^\infty\zeta(t)\,dt,
\qquad |g(y)|\ll y^{-1/2}\|v\|\ll k^{-1/2}\|v\|.
$$

这里使用 $W_N(t)\ge t^3/2$（$Nt\ge1$）和 Cauchy–Schwarz。对输出窗口同样从 $\infty$ 积分导数，得到

$$
|f(u)|\ll \|v_f\|\begin{cases}
u^{-1/2},& Nu\ge1,\\
u^{-1/2}(Nu)^{-\beta},& Nu<1.
\end{cases}
$$

第二个界来自 $W_N(t)\ge t^3(Nt)^{2\beta}/2$ 在 $t\le1/N$ 成立，并在 $1/N$ 处分开积分 $W_N^{-1}$。因 $\beta<1/2$，有 $\int_0^\rho|f(u)|\,du\ll(\sqrt\rho+N^{-1/2})\|v_f\|$。

## 矩阵元估计

对实窗口 $f,g$，原算子的配对是下面的算术项减模型项。复向量可分为实部与虚部，范数估计只多一个绝对常数。两项均可在 $1\le k\le B+1$ 上求和，因为其余项由支撑为零。

$$
\begin{aligned}
L_{\mathrm{ar}}&=\frac1N\sum_{k}\sum_{s\in\{-1,1\}} s
\sum_{\substack{1\le m\le\rho N\\(m,N)=1}}
\Lambda(m)\Lambda(kN+s m) f(m/N)g(k+s m/N),\\
L_{\mathrm{md}}&=\sum_k\mathfrak S(kN)\int_0^\rho f(u)[g(k+u)-g(k-u)]\,du .
\end{aligned}
$$

两个 Riesz 密度都光滑且紧支撑，可以用 [`appendixBand_original_representation`](../lean/paper/src/LiLiuBandThreshold.lean#L23) 接到原 Hardy 空间，再用 [`original_residual_trace_inner`](../lean/paper/src/LiLiuBandThreshold.lean#L62) 计算原算子矩阵元。算术减模型公式见 [`residual_matrix_green_load`](../lean/paper/src/WeightedGreenWindow.lean#L190) 和 [`lambdaSum`](../lean/paper/src/Identity.lean#L25)。

求和所需的奇异级数界来自 $\mathfrak S(N)\gg1$ 和

$$
\frac{\mathfrak S(kN)}{\mathfrak S(N)}\le E(k)
:=\prod_{p\mid k,\ p>2}\left(1+\frac1{p-2}\right),\qquad
\sum_{k\le K}\frac{E(k)}{\sqrt k}\ll\sqrt K .
$$

展开 $E(k)$ 为奇数平方自由因子的和，得到 $\sum_{k\le K}E(k)\le K\prod_{p>2}(1+1/[p(p-2)])\ll K$，再用分部求和。于是模型项至多为 $O(\sqrt B\,(\sqrt\rho+N^{-1/2})\mathfrak S(N)\|v_f\|\|v\|)$。

算术项按每个 $k,s$ 分三段估计。先取 $m\le\sqrt N$，由 $|f(m/N)|\ll\sqrt{N/m}\|v_f\|$、$\Lambda(kN+s m)\ll\log N$ 和 $\sum_{m\le\sqrt N}\Lambda(m)/\sqrt m\ll N^{1/4}$，得到 $O(k^{-1/2}N^{-1/4}\log N\|v_f\|\|v\|)$。最后一个和用 Chebyshev 的 $\sum_{m\le X}\Lambda(m)\ll X$ 分部求和。

对 $m>\sqrt N$，若任一自变量是指数至少为 $2$ 的素数幂，则每个 $k,s$ 至多有 $O(\sqrt N)$ 个这样的 $m$。对 $m$ 本身直接按指数计数。对 $kN+s m$，候选项落在 $[kN-\rho N,kN+\rho N]$。这个区间有 $O(1+N/\sqrt{kN})$ 个平方，而指数 $e\ge3$ 每个至多有 $O(1+N/(kN)^{2/3})$ 个整数幂，由 $e$ 次根的导数得到。指数只有 $O(\log N)$ 个，因为 $k\le N+1$。这些项的贡献为 $O(k^{-1/2}N^{-1/4}(\log N)^2\|v_f\|\|v\|)$。

剩下的项需要 $m,kN+s m$ 都是素数。在 $H\le m<2H$ 且 $\sqrt N\le m\le\rho N$ 的每一段，下一节的上界筛给出至多 $O(\mathfrak S(kN)H/(\log H)^2)$ 对。两个 von Mangoldt 权重的乘积至多为 $O((\log H)^2)$，因为 $H\ge\sqrt N$ 且 $k\le N+1$。这段贡献至多为

$$
O\left(k^{-1/2}\mathfrak S(kN)\sqrt{H/N}\,\|v_f\|\|v\|\right).
$$

对 $H$ 做几何求和，得到 $O(\sqrt\rho)$ 的因子。再对 $k$ 求和，并用 $\mathfrak S(N)\gg1$ 吸收素数幂与小 $m$ 的绝对误差，得到所述的统一配对界。稠密性和每个 $T_N$ 的有界性将其延伸到算子范数。

## 两个线性式的统一上界筛

令 $M=kN$，$s\in\{-1,1\}$。筛除 $m(M+s m)$ 的小素因子时，素数 $p$ 下的禁类数 $\nu(p)$ 在 $p\mid M$ 时为 $1$，否则为 $2$。由于 $M$ 偶，$\nu(p)<p$。对平方自由数 $d$ 乘法扩张 $\nu$，置 $g_d=\nu(d)/d$，$h_d=\prod_{p\mid d}(g_p^{-1}-1)$，以及 $G(z)=\sum_{r\le z,\ r\ \mathrm{sf}} h_r^{-1}$。

考虑平方自由 $d\le z$ 上的权重 $\lambda_d$，令

$$
y_r=\frac{\mu(r)}{G(z)h_r},\qquad
\lambda_d g_d=\sum_{\substack{r\le z,\ r\ \mathrm{sf}\\d\mid r}}\mu(r/d)y_r.
$$

则 $\lambda_1=1$，且 $\sum_{d:\,r\mid d}\lambda_d g_d=y_r$。由 $g_{[d,e]}=g_d g_e\sum_{r\mid(d,e)}h_r$ 可知主二次型等于 $\sum_r h_r y_r^2=1/G(z)$。展开筛平方 $\bigl(\sum_{d\mid m(M+s m)}\lambda_d\bigr)^2$，用长度至多 $H$ 的区间里模 $[d,e]$ 的计数误差 $O(\nu([d,e]))$，得到筛余数至多为 $H/G(z)+O(z^8)$。误差界用的是

$$
|\lambda_d|\le (g_d h_d)^{-1}=\prod_{p\mid d}(1-g_p)^{-1},
\qquad |\lambda_d|\nu(d)\le d^3.
$$

第一个界由定义式取绝对值并写 $r=dt$ 得到。第二个界逐素数成立，因每个因子 $\nu(p)/(1-g_p)\le6\le p^3$。

为估计 $G(z)$，只用素因子 $p\le z^{1/8}$。总权重 $\sum_r h_r^{-1}$ 是 $\prod_{p\le z^{1/8}}(1-g_p)^{-1}$。归一化后，每个 $p$ 被纳入 $r$ 的概率独立且等于 $g_p$，故 $\mathbb E[\log r]=\sum_{p\le z^{1/8}}g_p\log p\le\tfrac14\log z+O(1)$。至少半数权重满足 $r\le z$。另一方面，用 Mertens 乘积公式和奇异级数的 Euler 乘积，令 $y=z^{1/8}$ 有

$$
\prod_{p\le y}(1-g_p)^{-1}
=\frac{\prod_{p\le y}(1-1/p)^{-2}}
{\prod_{p\le y}(1-g_p)/(1-1/p)^2}
\gg \frac{(\log z)^2}{\mathfrak S(M)} .
$$

截断分母至多是完整奇异级数的绝对常数倍，因为漏掉的非整除素数因子的乘积有绝对正下界，漏掉的整除素数因子均大于 $1$。故 $G(z)\gg(\log z)^2/\mathfrak S(M)$，常数对 $M$ 一致。取 $z=H^{1/16}$，两个待计数素数均大于 $z$，并且 $O(z^8)=O(\sqrt H)$ 被主上界吸收。互素限制 $(m,N)=1$ 可以在这个上界中直接舍去。

## 与原始 (S) 的关系

结合本笔记的上界，[原始负频判据](../lean/paper/src/LiLiuOneSided.lean#L218) 等价于下面两个估计同时成立。

1. 大坐标输入紧性 $\displaystyle\lim_{B\to\infty}\limsup_{N\to\infty,\,2\mid N}\|T_NP_{(B,\infty)}\|/\mathfrak S(N)=0$。自伴性给出相应的大坐标输出紧性。
2. 对每个固定 $0<\rho\le1/8$ 和 $B>1/2$，紧区间块 $\|P_{[\rho,B]}T_N P_{[1/2,B]}\|/\mathfrak S(N)$ 对所有充分大的偶数趋于零。

分解 $T_NQ$ 时先选大 $B$ 控制两侧的大坐标，再选小 $\rho$ 控制本笔记的输出块，最后控制剩余的紧区间块。反向蕴涵来自两个估计中的输入区间均包含在 $[1/2,\infty)$ 内，且正交投影是压缩映射。这两个估计仍待证。
