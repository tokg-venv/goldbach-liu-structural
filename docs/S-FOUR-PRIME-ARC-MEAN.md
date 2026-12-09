# 扩宽高导子弧与去掉弧外对角项

沿用[二进高导子的带符号公式](S-FOUR-PRIME-DYADIC-CHARACTERS.md#保持落点奇偶的-fourier-公式)。这里 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$，$M=15015\cdot2^b$，$b\ge2$。在 Dirichlet GRH 下，可扩大已有的窄弧，同时可在任意弧集合上剔除短变量重合或长变量重合的项。大分母部分的非对角相关仍待估计。

## 对弧偏移也作均方

设 $\nu=\chi$ 或 $\eta$，并取 $v_2(q)<b$。用原来分裂 $x=g y$、$g\mid q^\infty$ 和展开模 $q/(q,g)$ 乘法字符的方法。每个字符的系数 Dirichlet 级数记为 $D_\xi(z)$。由高导子长和的证明，在 $\sigma=1/2+\delta$ 上有

$$
|D_\xi(\sigma+i\gamma)|\ll_\varepsilon N^\varepsilon(1+|\gamma|)^\varepsilon,
$$

导子均至多为 $2Mq$，乘积字符保持非主。这里和下文的参数至多为 $N$ 的固定次幂。令 $Z=X/g$、$\theta=X\beta$，其平滑加性和的 Mellin 权为 $F(u)e(\theta u)$，缩放因子为 $Z^z$。在 $|\theta|\le B$ 中，先保留 $|\gamma|\le C_F B$，其中 $B\ge1$。较大的 $\gamma$ 可在 $u$ 上反复分部积分，因 $F$ 的支撑离零有正距离，Mellin 变换的界为 $O_{F,A}((1+|\gamma|)^{-A})$。取 $A$ 足够大，截去的部分在下述均方界内。

在保留的积分中，先对 $\theta$ 作傅里叶 Plancherel，再把 $u$ 换成 $\log u$ 并对 $\gamma$ 用 Plancherel。因为 $u$ 在固定紧区间内，雅可比及 $u^\sigma F(u)$ 有界，得到

$$
\int_{|\theta|\le B}\left|
  \frac{Z^\sigma}{2\pi}\int_{|\gamma|\le C_F B}
  D_\xi(\sigma+i\gamma)Z^{i\gamma}
  \int F(u)e(\theta u)u^{\sigma-1+i\gamma}\,du\,d\gamma
 \right|^2\,d\theta
\ll_{F,\varepsilon} N^\varepsilon Z B.
$$

其中取充分小的 $\delta$，并把高度的小幂吸收到 $N^\varepsilon$。换回 $\beta$ 后，右侧为 $O(N^\varepsilon B/g)$。对既约分子 $a\bmod q$ 用字符 Parseval，Gauss 和平方总和与等重诱导使分子平均不增加 $q$ 因子。最后对 $g$ 及其平方自由因子用 Minkowski 和 $\sum_{g\mid q^\infty}\tau(g)/\sqrt g\ll_\varepsilon N^\varepsilon$，得

$$
\sum_{a\bmod q}^{*}\int_{-B/X}^{B/X}
   |L_\nu^F(a/q+\beta)|^2\,d\beta
\ll_{F,\varepsilon}N^\varepsilon\varphi(q)B.
\tag{1}
$$

较宽的弧上，短素数的调制移动量为 $sN\beta$。取最近的整数，将小数部分吸收到固定光滑权中。对原调制的二进带 $V\le |v|<2V$，移动后的整数调制频率不超过 $O(V+N|\beta|)$。由[短素数的字符均方](S-FOUR-PRIME-LARGE-DIVISORS.md#对调制也作均方)的未加权版本，该带贡献除以 $V$ 后为 $O_f(N(1+N|\beta|/V)(\log(2N))^C)$，零调制并入 $V=1$。展开有理加性字符时用绝对和 $\ll\sqrt q$，所以对固定既约分子有

$$
\sum_{|v|\le R}w_v|A_{\nu,v}^{(i)}(a/q+\beta)|^2
\ll_f qN(1+N|\beta|)(\log(2N))^C .
\tag{2}
$$

在两侧高导子的积分表示中，用 (2) 对调制作 Cauchy–Schwarz，再用 (1) 对既约分子和 $\beta$ 作 Cauchy–Schwarz。对 $q\le P$ 且 $v_2(q)<b$、$|\beta|\le B/X$ 的弧，带符号积分贡献至多为

$$
O_{f,\psi,\varepsilon}\left(
 \frac MN N^\varepsilon\,\frac{P^3B(1+B/K)}N\right).
\tag{3}
$$

同一界也适用于这些弧的任意可测子集。求和用 $\sum_{q\le P}q\varphi(q)\ll P^3$。与旧的逐点长和界相比，这里把宽度的一个 $B$ 因子换成了均方。

最高阶 $M=N/2$ 上，(3) 例如处理以下三块。弧宽指 $|\beta|$ 的上限，误差省略 $N^\varepsilon$。

| 分母上限 | 弧宽 | 带符号贡献上界 |
| --- | --- | --- |
| $N^{8/25}$ | $N^{3/100}/X$ | $N^{-1/100}$ |
| $N^{1/4}$ | $N^{11/50}/X$ | $N^{-1/100}$ |
| $N^{13/40}$ | $N^{1/100}/X$ | $N^{-3/200}$ |

取第一、二块中原窄弧之外的部分，便得到小分母肩部的幂节省。第三块也处理 $N^{8/25}<q\le N^{13/40}$ 的一段较大分母。对其余层级可保留 $v_2(q)<b$ 的分母；由于 $\sum M/N$ 有界，所有这些弧可以直接加总。

## 任意弧集合上的短变量对角

设 $E\subseteq\mathbb T$ 可测，在两侧高导子的积分中展开短素数和。$p=p'$ 的一项与 $\alpha$ 和调制 $v$ 无关，字符是 $\overline\chi\eta$。它在二进分量仍具有最高导子，故短素数对角和由 GRH 界为 $O_f(\sqrt N(\log(2N))^C)$，光滑权中额外的 $\log p$ 和 $(p/N)^i$ 均可保留。两个长和用全圆周的 Parseval，

$$
\int_E |L_\chi^{F_1}L_\eta^{F_2}|\,d\alpha
\ll_\varepsilon XN^\varepsilon,
$$

因为 $U_D(x)\ll_\varepsilon N^\varepsilon$ 且平滑支撑有 $O(X)$ 项。归一化后，短变量对角在任意 $E$ 中为

$$
O_{f,\psi,\varepsilon}\bigl((M/N)N^\varepsilon K/\sqrt N\bigr).
\tag{4}
$$

此处界允许只取原窄弧的补集，因而可直接用于分段积分。

## 任意弧集合上的长变量对角

长变量重合时，需要对非主字符 $\nu=\chi\overline\eta$ 证明

$$
\sum_x \nu(x) U_D(x)^2 F(x/X)\ll_{F,\varepsilon}N^\varepsilon\sqrt X .
\tag{5}
$$

这里 $F$ 是两个长窗口的乘积。先不限制除数 $d,e$。在绝对收敛区域写

$$
\begin{aligned}
\mathcal D(z;u,v)
 &=\sum_x\frac{\nu(x)}{x^z}
     \sum_{d,e\mid x}\frac{\mu(d)\mu(e)}{d^u e^v}\\
 &=L(z,\nu)\prod_p(1-A_p-B_p+C_p),
\\[-2pt]
A_p&=\nu(p)p^{-z-u},\quad
B_p=\nu(p)p^{-z-v},\quad C_p=\nu(p)p^{-z-u-v}.
\end{aligned}
$$

局部多项式来自平方自由的 $d,e$，两者同时含 $p$ 时最小公倍数只含一个 $p$。将一次项提出，

$$
\mathcal D(z;u,v)
=\frac{L(z,\nu)L(z+u+v,\nu)}
        {L(z+u,\nu)L(z+v,\nu)}\mathcal G(z;u,v).
$$

剩余局部因子为 $(1-A_p-B_p+C_p)(1-C_p)/((1-A_p)(1-B_p))$，与 1 的差是这些变量的二次项。在 $\Re z\ge1/2+\delta$、$\Re u,\Re v\ge-\delta/8$ 的相关区域中，$\mathcal G$ 绝对收敛且一致有界。GRH 下的 $L$ 函数与倒数 $L$ 函数次幂界适用，因为 $\nu$ 非主。用固定小圆盘的 Cauchy 估计，$\partial_u\partial_v\mathcal D$ 也有次幂界，它对应 $\log d\log e$ 的权重。

写 $\mathbf1_{d>D}=1-\mathbf1_{d\le D}$，对两个硬截断分别用截点 $D+1/2$、高度 $N^4$ 的 Perron 公式，Perron 直线为 $1/\log(2N)$。展开为四项，每项用 Mellin 反演平滑 $x$，把 $z$ 移到 $1/2+\delta$。两条 Perron 积分的长度只带来对数与任意小幂，Mellin 权在竖直方向快速衰减。截断误差可以在 $x\ll X$ 的原和中估计：$d,e$ 为整数而截点为半整数，因而每个截断误差为 $O((D+1)N^{-4}( (D+1)/d)^{1/\log(2N)})$ 或相应的 $e$ 项。除数函数和对数权可由 $N^\varepsilon$ 吸收。取足够小的 $\delta$，即得 (5)。

现在用 (5) 控制长变量对角的系数，对两个短和用全圆周上的 Parseval 和 Cauchy–Schwarz。在任意 $E$ 中，归一化长变量对角为

$$
O_{f,\psi,\varepsilon}\bigl((M/N)N^\varepsilon \sqrt X/N\bigr).
\tag{6}
$$

两类对角的交集可直接用两个对角系数的界。由于 $\sum M/N$ 有界，(4)、(6) 可在全部高阶层级加总。

## 剩余积分

小分母离开原窄弧的一部分已由 (3) 控制。对未被扩宽弧覆盖的频率，可在两侧展开中只保留 $p\ne p'$ 且 $x\ne x'$ 的项，误差由 (4)、(6) 给出。这两个条件都作用在尚未完成 Fourier 正交的弧外积分中。大分母的非对角积分及更远的偏移尚未证出趋零，因此最高阶和总加权项仍未闭合。以上推导尚未形式化为 Lean。

平均辅助字符后，原弧掩码补集的落点失配在最高阶有幂节省。匹配项还可排除较短素数间距和高二进公因子。[弧外积分的落点失配](S-FOUR-PRIME-ARC-MISMATCH.md)
