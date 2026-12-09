# 匹配项的采样剩余类与较低二进层级

沿用[匹配项的二进字符核](S-FOUR-PRIME-ARC-MISMATCH.md#剩余匹配项的二进字符核)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、$D=\lfloor N^{49/100}\rfloor$、第二个 bump $f$、$w_v=(1+|v|)^{-1}$ 和固定窗口 $\psi$。在最高阶，保留的匹配项对每个除数对至多有一个采样落点。二进完全和界适用于未采样的剩余类，在当前最高阶范围内还不足以改进直接计数。另一方面，在 Dirichlet GRH 下，随分母收窄的圆法弧将可整体剔除的二进采样模数推进到 $N^{9/50}$。

## 最高阶的匹配项

令 $M=N/2$，$Y=X/M=2K$。在匹配项中，两个长变量为 $x=Mh+sp,\,x'=Mh+sp'$，其中 $p,p'$ 为真实短素数，$s=\pm1$，并保留 $|p-p'|>N^{3/4}$。展开长权 $U_D(x)U_D(x')$ 后，固定 $d,e>D$。因 $p,p'$ 均与 $M$ 互素，任何可行的 $d,e$ 也与 $M$ 互素。若 $g=(d,e)$，需有 $g\mid(p-p')$。令 $\ell=[d,e]$，则两个除数条件等价于

$$
h\equiv-s\overline M p\pmod d,\qquad
h\equiv-s\overline M p'\pmod e,
$$

它们在相容时给出唯一的 $h_0\bmod\ell$。这里逆元可统一取模 $\ell$ 的逆元。已知可以剔除 $g>KN^\eta$ 的项，取固定 $0<\eta<2/25$。于是余下的 $\ell$ 满足

$$
\ell=de/g\gg N^{39/50-\eta},\qquad
X/\ell\ll N^{21/50+\eta}=o(\sqrt M).
\tag{1}
$$

特别地，$\ell\gg Y$，取 $0\le h_0<\ell$ 后，带符号采样核恰为 $(-1)^{h_0}\psi(h_0/Y)$。这里只保留了一个实际落点的符号，因而不能在同一个剩余类里对两个相邻采样落点配对。

### 完全和可用的范围

对 $r=s(p'-p)$，考察 $G_r(x)=\chi(x)\overline{\eta(x+r)}$，其中 $\chi$ 是模 $2M$ 的最高二进导子字符，$\eta$ 因子化通过 $M$。在未加采样条件时，$d\mid x$、$e\mid x+r$ 给出一个模 $\ell$ 的剩余类。因为 $(\ell,2M)=1$，对该进程作 Poisson 完成，二进完全和界给出

$$
\left|\sum_{x\equiv c\bmod\ell} F(x/X)G_r(x)\right|
\ll_{F,A}\sqrt M\min\left\{1,\left(\frac{M\ell}{X}\right)^A\right\},
\qquad A>0 .
\tag{2}
$$

事实上，把 $x=c+\ell k$ 代入，$k$ 上的周期 Fourier 变换在零频率为零，非零频率的绝对值为 $O(\sqrt M)$。零频率消失也可直接由 $G_r(c+\ell(k+M))=-G_r(c+\ell k)$ 得到。Poisson 的光滑权为 $(X/\ell)\widehat F(jX/(2M\ell))$ 乘一个单位相位，对 $j\ne0$ 求和得 (2)。在最高阶保留的范围 (1) 内，逐类直接计数已给出 $O_F(1+X/\ell)$，小于 (2) 的 $O_F(\sqrt M)$。

加入真正的采样条件时，一个模 $M$ 的类在模 $2M$ 下只有两个提升。仍取偶数差 $r=s(p'-p)$，则对整数 $a$ 精确有

$$
\sum_{\substack{x\bmod 2M\\ x\equiv sp\bmod M}}
 G_r(x)e(ax/(2M))
=G_r(sp)e(asp/(2M))(1-(-1)^a).
$$

固定短素数后，采样进程内的两点确实异号；实际光滑窗口和除数条件只留下至多一个。要使最高阶趋零，还需对真实短素数 $p,p'$、$\mu(d)\mu(e)\log d\log e$ 与 $(-1)^{h_0}\psi(h_0/Y)$ 的联合和取节省。这个结论也指出了完整二进字符核的平方根节省落在哪一层求和上。

## 较低层级的稠密能量

对 $|v|\le R$，取[稀疏圆法](S-FOUR-PRIME-SPARSE.md#主弧误差的幂节省)中的短素数和 $A_v(-s\alpha)$ 与长素数和 $B(\alpha)$，长窗口在涉及的 $n+sp$ 上为 1。置 $Q=\lfloor N^{39/100}\rfloor$。对每个既约 $a/q$、$q\le Q$，在 $\alpha$ 中同时取以下两条弧：

$$
|\alpha-a/q|\le 4Q/(qN),\qquad
|\alpha-a/q-sv/N|\le 4Q/(qN).
$$

第一条含长素数和的主峰，第二条含短素数和的主峰。来自不同有理中心的弧不相交：将间距与宽度同乘 $qq'$，宽度和中心相对平移的损失至多为 $O(Q^2/N+RQ^2/N)=o(1)$。同一中心的两条弧取并集。令 $F_v=A_v B$，并在每个这样的并集上从 $F_v$ 减去主项乘积 $A_0B_0$，所得函数为 $G_v$。

弧外，$-s\alpha+v/N$ 有分母处于 $(Q,N/Q]$ 的 Dirichlet 逼近，否则它落入第二条弧。由[素数次弧界](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)，$A_v\ll NQ^{-1/2}(\log(2N))^C$。结合长和的 Parseval，弧外对 $\|G_v\|_2^2/N^3$ 的贡献为 $O((K/Q)(\log(2N))^C)$。

弧上写 $u=N(\alpha-a/q)$。短、长 GRH 误差的逐分子平方界分别为 $O(qN(1+|v-su|)(\log(2N))^C)$ 和 $O(qX(1+K|u|)(\log(2N))^C)$。对既约分子求平均平方后，每条界都少一个 $q$。并集里至少一个偏移量 $|u|,|v-su|$ 不超过 $4Q/q$，另一个至多为 $R+4Q/q$。于是：

- 短误差乘长主项，使用长主项的平方积分 $O(X/\varphi(q)^2)$，在归一化的平方和中贡献 $O(K(R+Q)(\log(2N))^C/N)$。
- 长误差乘短主项，使用短主项的平方积分 $O(N/\varphi(q)^2)$，贡献 $O(K^2(R+Q)(\log(2N))^C/N)$。
- 两个误差相乘，对其中一个用分子平均平方。对给定 $q$，分子平方和至多为 $O(\varphi(q)NXKQ(R+Q/q)(\log(2N))^C)$。弧长为 $O(Q/(qN))$，故双误差贡献至多为 $O(K^2 RQ^3(\log(2N))^C/N^2)$。

这些估计合起来给出

$$
\frac{\|G_v\|_2^2}{N^3}
\ll_f \left(\frac KQ+\frac{K(R+Q)}N+
 \frac{K^2(R+Q)}N+\frac{K^2RQ^3}{N^2}\right)(\log(2N))^C
\ll_f N^{-19/100}(\log(2N))^C.
\tag{3}
$$

对每个有理中心，弧并集含第一条弧，且 $XQ/(qN)\ge K$。因此把被减去的主项积分延伸到整条实轴的误差为任意幂小。主项仍为 $NJ_v$ 乘以分母至多为 $Q$ 的奇异级数，其中 $J_v=\int f(x)e(vx)\,dx$。补全奇异级数在每个所用系数上的归一化误差为 $O_\varepsilon(Q^{-1}N^\varepsilon)$。

## 采样与加总

对任一二进采样模数 $M$，(3) 经过 Parseval 和 $M/N$ 的采样归一化，给出中心化素数系数的加权能量界

$$
O_{f,\psi,\varepsilon}\bigl(MN^{-19/100+\varepsilon}+KQ^{-2}N^\varepsilon\bigr).
$$

旧的[逐点 Ramanujan 替换](S-FOUR-PRIME-HIGH-SHELLS.md#在所有二进层级上替换余项)和[真实短素数及长除数替换](S-FOUR-PRIME-PRIME-WEIGHT.md)对这一采样范数仍有幂节省。于是可将低阶截点提高到不超过 $N^{9/50}$ 的最大二进采样模数，截点能量为 $O_\varepsilon(N^{-1/100+\varepsilon})$。对 $2M\le N^{9/50}$ 的层级，带符号差值绝对值至多为两个采样能量之和；对这些层级加总仍有幂节省。

最高阶保留的长周期类并未由 (2) 或 (3) 消去。仍需要对每类至多一个落点的带符号和建立共同的算术相消估计，才能得到最高阶及总加权趋零。以上推导尚未形式化为 Lean。

进一步按合并模数和短素数间距分块，可逐块剔除含同余类主项的贡献，并控制合并模数小于 $N$ 除以对数幂的中心化块。[合并模数和间距分块](S-FOUR-PRIME-LCM-GAP-BLOCKS.md)
