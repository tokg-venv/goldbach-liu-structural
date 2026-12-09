# 弧外积分的落点失配

沿用[高导子 Fourier 公式](S-FOUR-PRIME-DYADIC-CHARACTERS.md#保持落点奇偶的-fourier-公式)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$D=\lfloor N^{49/100}\rfloor$、$w_v=(1+|v|)^{-1}$ 和 $\psi$。在最高阶，把辅助字符也平均之后，原弧掩码补集中的不等落点有幂节省。等落点的项还可剔除一段短素数间距和高二进公因子的部分。所余真实素数与 Möbius 权的带符号相关仍需估计。

## 平均辅助字符

设 $M=15015\cdot2^b$，$b\ge2$，$H=M/2$。在带符号 Fourier 公式里，辅助字符只需因子化通过模 $M$，且其二进导子为 $2^b$。可在模 $M$ 下对满足 $\eta(1+H)=-1$ 的所有 $\eta$ 取平均，并将它们诱导到模 $2M$。该平均在 $n'=x'-sp'$ 上给出

$$
\mathbf1_{H\mid n'}(-1)^{n'/H}.
$$

第一侧原来的字符平均给出 $\mathbf1_{M\mid n}(-1)^{n/M}$。这两个投影可以在限制 Fourier 积分的区域之前完成。用 $C_{i,F,v}(n)$ 表示公式中的归一化短素数与长除数卷积，短权为 $(p/N)^if(p/N)e(vp/N)\log p$，长权为 $U_D(x)F(x/X)$。则对可测 $E\subset\mathbb T$，平均后的限制积分是有限和

$$
\frac{M}{N}\sum_{|v|\le R}w_v
\sum_{\substack{M\mid n\\H\mid n'}}
(-1)^{n/M+n'/H}\widehat{\mathbf1_E}(n'-n)
\left(C_{0,W\psi,v}(n)-\frac{s}{K}C_{1,W\psi',v}(n)\right)
\overline{C_{0,W,v}(n')}.
\tag{1}
$$

在匹配项 $n=n'$ 上，第二个符号恒为 $+1$。对 $\psi((x-sp)/X)$ 的 Taylor 误差仍为 $O_\varepsilon(N^\varepsilon/K)$。这里的分段积分是对辅助字符先取平均所得；辅助手段固定为单个字符时，分段值可随字符而变。

## 两个落点不等时的弧掩码系数

令 $\mathfrak A$ 为按既约 $a/q$ 中心取的弧的并，$q\le P$，每个分母的半宽为 $\delta_q$，与分子无关。可以删去任意整组分母，且以下假定不同弧不交叠。[已有扩宽弧](S-FOUR-PRIME-ARC-MEAN.md#对弧偏移也作均方)的并集满足这个条件。对 $u\ne0$，

$$
\widehat{\mathbf1_{\mathfrak A}}(u)
=\frac1{\pi u}\sum_q c_q(u)\sin(2\pi u\delta_q),
\qquad
|\widehat{\mathbf1_{\mathfrak A}}(u)|\ll\frac{P\tau(|u|)}{|u|}.
\tag{2}
$$

这里 $c_q$ 为 Ramanujan 和；最后一步用 $\sum_{q\le P}\sum_{d\mid(q,u)}d\le P\tau(|u|)$。补弧在非零 $u$ 上有相反的系数。

每个 $C_{i,F,v}(n)$ 一致为 $O_f((\log(2N))^C)$。事实上，$|U_D(x)|\ll \tau(x)\log(2X)$，而在长度 $O_f(N)$ 的区间内，$\sum\tau(x)\ll (N+\sqrt X)\log(2X)$，由双曲法得到。固定非零差 $n'-n=H\ell$ 后，支持中只有 $O(X/M)$ 个 $n$。且 $\tau(H\ell)\le\tau(H)\tau(\ell)$、$\tau(H)\ll\log(2N)$。代入 (1)、(2)，非匹配项总计为

$$
O_{f,\psi}\left(\frac{KP}{M}(\log(2N))^C\right).
\tag{3}
$$

这里用了 $\sum_{1\le|\ell|\ll X/M}\tau(|\ell|)/|\ell|\ll(\log(2N))^2$。因此平均辅助字符后的补弧积分等于 $(1-|\mathfrak A|)\Delta_M$，误差为 (3) 加 $O_\varepsilon(N^\varepsilon/K)$，其中 $\Delta_M$ 是完整的带符号能量差。若把补弧换成 $\mathfrak A$，对应为 $|\mathfrak A|\Delta_M$，Taylor 误差再乘弧的测度。

取最高阶 $M=N/2$，以及此前最大的 $P=N^{13/40}$，(3) 为 $O(N^{-19/40}(\log(2N))^C)$。对所有 $M\ge N^{11/20}$ 的其余高阶层，(3) 至多为 $O(N^{-1/40}(\log(2N))^C)$，有 $O(\log N)$ 层可以加总。这个几何估计没有用到 GRH。完整的匹配项仍保留原来的奇偶权，也保留真实短素数与长 Möbius 权的相关。

## 匹配项中可剔除的短素数间距

在 $n=n'$ 时，长变量之差为 $s(p-p')$。将 $|p-p'|\le J$ 的项取绝对值。给定一个短素数，每个方向至多有 $O(1+J)$ 个配对。用 $2uv\le u^2+v^2$，再用

$$
\sum_{x\in I}\tau(x)^2
\le \sum_{x\in I}\tau_4(x)
\ll (|I|+X^{3/4})(\log(2X))^3
$$

即可保留对数次幂损失。最后一个界按四因子分解中最大的因子分类，其他三个因子的乘积至多为 $O(X^{3/4})$，再统计最大的因子在区间中的落点。这里短变量所走区间的长度为 $O(N)$，且 $X^{3/4}\ll N$。因此 $|p-p'|\le J$ 在匹配项上的总贡献为

$$
O_{f,\psi}\left(\frac{K(1+J)}N(\log(2N))^C\right).
\tag{4}
$$

同样地，若仅保留 $p\equiv p'\pmod{L_2}$，其中 $L_2$ 为二的幂，则每个短素数只有 $O(1+N/L_2)$ 个配对。这样的匹配项贡献为

$$
O_{f,\psi}\left(K\left(\frac1{L_2}+\frac1N\right)(\log(2N))^C\right).
\tag{5}
$$

所以可取 $J=N^{3/4}$ 或 $L_2$ 为紧邻 $N^{1/4}$ 的二次幂，两类项都以幂节省剔除。也可把 $J$ 取到 $N/K$ 除以充分大的对数幂。将任一短变量限制加入 (1) 后，(3) 的绝对值估计仍成立，因而这些剔除也适用于上述层级上的补弧积分。

## 剩余匹配项的二进字符核

可先核对匹配后自然出现的一个完全和。令 $m=b+1$，$\chi_2$ 的导子为 $2^m$，$\eta_2$ 因子化通过 $2^{m-1}$。对偶数差 $r$，定义

$$
S(a,r)=\sum_{x\bmod 2^m}\chi_2(x)\overline{\eta_2(x+r)}e(ax/2^m).
$$

则偶数 $a$ 时 $S(a,r)=0$，任意 $a$ 上 $|S(a,r)|\le 2^{\lceil m/2\rceil}$。证明取 $j=\lceil m/2\rceil$，写奇数 $x=y+2^j z$。两个字符在 $1+2^j\mathbb Z$ 上是线性的，对 $z$ 的和强制

$$
c/y-c'/(y+r)+a\equiv0\pmod{2^{m-j}},
$$

其中 $c$ 为奇数、$c'$ 为偶数，由两个导子条件得出。两个奇数 $y,y'$ 的左端之差除以 $y'-y$ 后是奇数单位，因而模 $2^{m-j}$ 至多有一个根，且只有奇数 $a$ 可能有根。在模 $2^j$ 下至多有 $2^{2j-m}$ 个提升。乘回 $z$ 和的长度即得结论。乘上模 $15015$ 的固定部分后，对应的完全和仍为 $O(\sqrt M)$。

这个完全和界控制单一长变量剩余类的光滑完成，但尚未控制两个 Möbius 权展开后所有剩余类、真实短素数对以及带符号的加总。筛去落点失配、高二进公因子和较短间距后，留下的是同一个落点上彼此分开的短素数对。最高阶与总加权能量的趋零仍待证明。以上推导尚未形式化为 Lean。

## 使用同一弧掩码加总所有层级

还有一种直接保留望远镜加总的分段方式。令 $b_v(n)=\sqrt{\psi(n/X)}B_v(n)$，其中 $B_v$ 是真实短素数与截断长除数的归一化卷积。对同一个弧集合 $E$，记

$$
J_m(E)=\frac mN\int_E\sum_{|v|\le R}w_v
  \left|\sum_{m\mid n}b_v(n)e(n\alpha)\right|^2d\alpha .
$$

$J_m(\mathbb T)=\mathcal E_m(B)$。以 $J_{2M}(E)-J_M(E)$ 定义每一层在 $E$ 上的贡献，所有高阶层从 $m_0$ 到 $N$ 精确加总为 $J_N(E)-J_{m_0}(E)$。这是共同弧掩码下的另一种分段方式，使用的是对两个完整采样能量的 Fourier 投影。

在最高层，展开 $J_N(\mathfrak A)$，以 (2) 估计所有 $n\ne n'$ 的项，得到

$$
J_N(\mathfrak A)=|\mathfrak A|\mathcal E_N(B)
 +O\!\left(\frac{KP}{N}(\log(2N))^C\right).
$$

在低阶截点 $m_0=15015\cdot2^{\lfloor(\log_2 N)/40\rfloor}$，有 $0\le J_{m_0}(\mathfrak A)\le\mathcal E_{m_0}(B)$。后者在 Dirichlet GRH 下已有[平方根比较和低阶界](S-FOUR-PRIME-HIGH-SHELLS.md#从逐点估计到同余类能量)，并由[真实短素数权重替换](S-FOUR-PRIME-PRIME-WEIGHT.md)延续到这里的 $B$，为 $O(N^{-c})$，其中 $c>0$。于是共同补弧上所有高阶层的和为

$$
(1-|\mathfrak A|)\bigl(\mathcal E_N(B)-\mathcal E_{m_0}(B)\bigr)
 +O\!\left(\frac{KP}{N}(\log(2N))^C+N^{-c}\right).
$$

因而在共同掩码下，无需逐个估计较小高阶层的失配。这个恒等式把剩余问题集中到最高层的真实素数与 Möbius 匹配和的趋零。

在最高阶，可精确比较二进完成界和保留除数对的进程长度；对较低层级，随分母收窄的圆法弧还可提高能量截点。[匹配项的采样剩余类与较低二进层级](S-FOUR-PRIME-MATCHED-CRT.md)
