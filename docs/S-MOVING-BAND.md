# 第二个 bump 的移动移位带

固定第二个 bump $f$，支撑为 $[0.001,0.01]$。沿用 [累计源](S-OUTER-GAPS.md) 中的归一化 $F(t)$，并令 $F_k$ 表示空隙 $G_k=[k+0.01,k+0.99]$ 上的常数值。预先取 $K=\lfloor N^{1/5}\rfloor$，定义

$$
M_N=\frac1K\sum_{K\le k<2K}\left|\frac{F_k}{k}\right|^2.
$$

采用 $k=K,\ldots,2K-1$，因为这些完整空隙正好落在物理输入区间 $[K,2K]$ 内。对这一固定 bump，空隙上的最优输入给出 $\|T_NP_{[K,2K]}\|/\mathfrak S(N)\gg_f\sqrt{M_N}$。因此任一无穷偶数子序列上的正上极限 $\limsup M_N>0$ 足以证伪 $(S)$。[连续范数公式](S-OUTER-GAPS.md#精确的输入区间范数)

## 先去掉能证明衰减的项

写同一个输出窗下每个移位的正负素数对计数差为

$$
D_{N,h}=\frac{1}{N\mathfrak S(N)}\sum_{(m,N)=1}
  \Lambda(m)f(m/N)\bigl[\Lambda(hN+m)-\Lambda(hN-m)\bigr].
$$

对充分大的偶数 $N$，一致地对 $1\le k\le 2K$ 有

$$
F_k=\sum_{h\le k}\sqrt h\, D_{N,h}+O_f(\sqrt k).
$$

对 $h\le 2K$，两个分支上的 von Mangoldt 加权绝对和均至多 $O_f(N\mathfrak S(hN))$。对素数项用 [两个线性式的上界筛](S-SMALL-OUTPUT.md#两个线性式的统一上界筛)，在长度 $\asymp N$ 的输出支撑上，两边的对数因子均为 $O(\log N)$。区间内的非素数素数幂至多 $O(\sqrt N)$ 个，由根函数的导数逐指数计数。指数和带来的 $O(N^{1/3}\log N)$ 也在这个界内。

替换 $\sqrt{h\pm m/N}$ 为 $\sqrt h$，每个分支的权重误差为 $O(h^{-1/2})$。模型的完整两支也带有一个 $O(h^{-1/2})$ 的差。故两种误差均累加为

$$
\ll_f\sum_{h\le k}\frac{\mathfrak S(hN)}{\mathfrak S(N)\sqrt h}\ll\sqrt k,
$$

最后一步是 [奇异级数的加权求和界](S-SMALL-OUTPUT.md#矩阵元估计)。因此模型与根号权重差的均方为 $O_f(K^{-1})$。前八个移位的累计质量 $F_8=O_f(1)$，其在移动带上的单独均方为 $O_f(K^{-2})$。由三角不等式，$\sqrt{M_N}$ 与只保留带符号素数对前缀后的均方根相差 $O_f(K^{-1/2})$。这把渐近问题归约到 $\sum_{h\le k}\sqrt h\,D_{N,h}$。直接对 $D_{N,h}$ 取绝对值只给出 $M_N\ll_f K$。

另一个无条件上界来自对这个前缀用 Cauchy–Schwarz，给出 $M_N\ll_f K^{-1}+\sum_{h\le2K}|D_{N,h}|^2$。因此证明这组移位的平均平方差为 $o(K^{-1})$ 已足够。若只掌握各移位的一致 $o(1)$，它可以控制展开后的对角部分，但交叉项仍需要带符号的相关估计。

## Dirichlet GRH 下的统一上界

在 Dirichlet GRH 下，对所有充分大的偶数 $N$ 有 $M_N\ll_f(\log N)^3$。用到对单个奇字符的一段均方估计，它比逐点套用显式公式少损失两个对数。

设 $\chi$ 是模 $N$ 的奇字符，$\Psi_\chi(x)=\sum_{n\le x}\Lambda(n)\chi(n)$。在 GRH 下，对 $X\ge2$，

$$
\int_X^{2X}|\Psi_\chi(x)|^2dx\ll X^2\log^2(2N).
\tag{1}
$$

对导子为 $q$ 的本原奇字符，显式公式在 $x>1$ 的非整数点把 $\Psi_\chi(x)$ 写成 $-\sum_\rho x^\rho/\rho$ 加上 $O(\log(2q))$ 的项，对 $x\ge2$ 一致。常数项包含 $-L'(0,\chi)/L(0,\chi)$。奇字符的函数方程将其化到 $1$，而 $L'/L$ 在 $1$ 和 $2$ 的差由 Hadamard 乘积及 $\sum_\rho(1+|\Im\rho|^2)^{-1}\ll\log(2q)$ 控制。其余平凡零点项在 $x\ge2$ 绝对有界。若 $\chi$ 非本原，还须去除基素数整除 $N$ 的素数幂，此举至多增加 $O(\log(2N)\log x)$，仍可纳入 (1)。

对零点和令 $x=Xe^v$，在 $0\le v\le\log2$ 上考察 $x^{-1/2}\sum_\rho x^\rho/\rho$。给 $v$ 取一个在该区间上至少为 $1$ 的非负光滑紧支撑权重。其 Fourier 变换按 $O((1+|u|)^{-2})$ 衰减。将零点虚部按单位区间分组，组内系数绝对值之和由标准的局部零点计数控制为 $A_j\ll\log(2q(2+|j|))/(1+|j|)$。展开平方再用可和卷积界，积分至多为 $O(\sum_j A_j^2)=O(\log^2(2q))$，对零点截断一致。由显式公式及 Fatou 引理得到 (1)。

令 $B_\chi(x)=\sum_{n\le x}\Lambda(n)\chi(n)\sqrt{n/N}$。分部求和和 (1) 给出

$$
\int_X^{2X}|B_\chi(x)|^2 dx\ll \frac{X^3}{N}\log^2(2N).
\tag{2}
$$

其中积分项用 $\int_H^{2H}|\Psi_\chi(u)|u^{-1/2}\,du\ll H\log(2N)$ 在二进区间上求和。小于 $2$ 的区间没有 von Mangoldt 质量。

现在用 [奇字符的精确前缀公式](S-OUTER-GAPS.md#用奇字符控制极远输入)。固定 bump 远离零，字符 Parseval 给出

$$
\frac1{\varphi(N)}\sum_\chi\left|\sum_{(m,N)=1} \Lambda(m) f(m/N)\overline{\chi(m)}\right|^2
\ll_f N\log N .
$$

对字符用 Cauchy–Schwarz，对 $t\in[K,2K]$ 使用 (2) 且 $x=Nt$。计入原公式中的 $1/(N\mathfrak S(N))$ 之后，算术前缀的平方积分至多为 $O_f(K^3(\log N)^3)$。去掉的 $n=m$ 项为 $O_f(\log N)$，模型的完整移位前缀为 $O_f(\sqrt t)$，未完成的一个移位为 $O_f(t)$，均可吸收。每个 $G_k$ 长度为 $0.98$ 且 $F(t)=F_k$，因此

$$
M_N\ll \frac1{K^3}\int_K^{2K}|F(t)|^2dt\ll_f(\log N)^3.
$$

这个上界适用于所有充分大的偶数，也适用于扫描的倍增族。它仍未给出有界常数或衰减。要证明这一段消失，需要对奇字符和式的整体相关再取得节省，或者直接证明带符号素数对前缀的均方趋零。这一估计及归约是经典推导，尚未形式化为 Lean。

显式公式与局部零点数的标准形式见 Davenport, *Multiplicative Number Theory*, 3rd ed.。区间证书与复跑说明见 [移动带实验](../experiments/fixed_window_scan/README_BUMP2_MOVING_BAND.md)。

第八个移位之后的均方已进一步拆成对角和跨移位项，并认证到 $j=19$。交叉项可以归约为滞后相关，GRH 下接触较早移位的一部分交叉项一致趋零。[跨移位推导](S-MOVING-BAND-CROSS.md)
