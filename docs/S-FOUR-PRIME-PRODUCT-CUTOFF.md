# 长因子合成模数的截断

沿用[最高阶的小因子卷积](S-FOUR-PRIME-TWO-FACTORS.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$、真实短素数权重和光滑窗 $\psi$。取 $U=\lfloor N^{11/100}\rfloor$、$T=\lfloor N^{27/100}\rfloor$、$Q=\lfloor N^{49/100}\rfloor$。在 Dirichlet GRH 下，先前留下的 $a,b>U$ 中，满足 $tab\le Q$ 的全部项可再剔除。这个界针对的是乘积的硬截断，在每个二进采样层上的加权平方误差为 $O_\varepsilon(N^{-1/50+\varepsilon})$。

## 截断后的真素数同余类

在偶数落点 $n\asymp X$，设 $s=\pm1$，所要剔除的系数为

$$
C_v(n)=\frac1{N\mathfrak S(N)}
 \sum_{p\ {\rm prime}}\log p\,f(p/N)e(vp/N)
 \sum_{\substack{abtk=n+sp\\a,b>U,\ t\le T\\tab\le Q}}
 \mu(a)\mu(b)\log(abk).
\tag{1}
$$

固定 $t,a,b$，短素数满足 $p\equiv-sn\pmod{tab}$。又因为 $p\ll_f N$，可将 $\log(abk)=\log((n+sp)/t)$ 换成 $\log(n/t)$，点态误差为 $O_\varepsilon(N^\varepsilon/K)$。这一步用的是四元整除因子计数的 $N^\varepsilon$ 界。用剩余类公式时先作合成模数截断，再剔除先前已估计的大平方因子项。

取二进采样模数 $M$，$Y=X/M$。如[短素数剩余类误差的证明](S-FOUR-PRIME-TWO-FACTORS.md#短素数的剩余类误差)，按奇数模数 $q=tab\le Q$ 合并之后，每个系数绝对值至多为 $O_\varepsilon(N^\varepsilon)$。对应的真素数误差在剩余类与调制上的平方和为 $O_f(N(\log(2N))^C)$。因为 $(M,q)\le15015$，每个剩余类在 $h$ 窗口上最多出现 $O_\psi(1+Y/q)$ 次。归一化后，这些误差在加权能量中的贡献为

$$
O_{f,\psi,\varepsilon}\left(
 N^\varepsilon\,\frac{KQ+Q^2}{N}\right).
\tag{2}
$$

余下的主项有额外限制 $tab\le Q$。它需要保住两个 Möbius 尾和的相消。

## 乘积硬截断的双 Möbius 尾和

对 $q_0\ge1$，考虑

$$
\mathcal M(n,t;q_0)
=\sum_{\substack{a,b>U\\ab\le q_0/t}}
 \frac{\mu(a)\mu(b)}{\varphi(tab)}\mathbf1_{(tab,n)=1}.
$$

以下对 $q_0\le Q$ 一致证明

$$
|\mathcal M(n,t;q_0)|\ll_\varepsilon \frac{N^\varepsilon}{U\varphi(t)} .
\tag{3}
$$

若 $(t,n)>1$，该和为零。否则，和[矩形截断时一样](S-FOUR-PRIME-TWO-FACTORS.md#主项中的双-möbius-相消)，双变量函数
$\mu(a)\mu(b)\mathbf1_{(ab,n)=1}\varphi(t)ab/\varphi(tab)$
是系数 $g(r,\ell)$ 和 $\mu\otimes\mu$ 的双卷积，并且

$$
\sum_{r,\ell\ge1}\frac{|g(r,\ell)|}{\sqrt{r\ell}}\ll_\varepsilon n^\varepsilon.
$$

卷开后只需对 $t r\ell\le q_0$ 的项估计

$$
\sum_{\substack{a'>U/r,\ b'>U/\ell\\ a'b'\le q_0/(tr\ell)}}
 \frac{\mu(a')\mu(b')}{a'b'}.
\tag{4}
$$

设 $\sigma=1/\log(2N)$，在 $\Re z=\sigma$ 上定义
$F_L(z)=\sum_{m>L}\mu(m)m^{-1-z}$。RH 下对任意固定 $\varepsilon>0$，有

$$
F_L(\sigma+i\gamma)\ll_\varepsilon
 \max(1,L)^{-1/2+\varepsilon}(2+|\gamma|)^\varepsilon
\qquad(0<L\ll N).
\tag{5}
$$

证明时先用移位的倒数 $\zeta$ 函数估计
$\sum_{m\le x}\mu(m)m^{-i\gamma}
\ll_\varepsilon x^{1/2+\varepsilon}(2+|\gamma|)^\varepsilon$。
在 Perron 公式中截到高度 $x^2$，把积分移至固定的 $\Re z=1/2+\delta$，用 RH 下的次幂倒数界。截点可取相邻半整数，截断误差由 $|\mu(m)m^{-i\gamma}|\le1$ 控制。然后对实权 $m^{-1-\sigma}$ 分部求和得 (5)。$L<1$ 时也可直接用 $1/\zeta(1+\sigma+i\gamma)$。

对 (4) 用 Perron 公式，令 $x=\lfloor q_0/(tr\ell)\rfloor+1/2$，积分高度取 $N^4$。被积的 Dirichlet 级数为 $F_{U/r}(z)F_{U/\ell}(z)$。由于 $x$ 为半整数，截断误差至多

$$
O\left(\frac{x+1}{N^4}\,x^\sigma \zeta(1+\sigma)^2\right).
$$

在该积分上用 (5)，并将高度的任意小幂吸收到 $N^\varepsilon$，得 (4) 为

$$
O_\varepsilon\!\left(N^\varepsilon
 \max(1,U/r)^{-1/2}\max(1,U/\ell)^{-1/2}\right)
 \ll_\varepsilon N^\varepsilon\sqrt{r\ell}/U.
$$

将 $g(r,\ell)/(r\ell)$ 加回即得 (3)。于是 (1) 的主项有点态界 $O_\varepsilon(N^\varepsilon |J_v|/U)$，其中 $J_v=\int f(x)e(vx)\,dx$，因为 $\sum_{t\le T}1/\varphi(t)$ 至多对数次幂。乘上采样权及调制权，并与 (2) 合并，得到

$$
\mathcal E_M(C)\ll_{f,\psi,\varepsilon}
 N^\varepsilon\left[\frac{KQ+Q^2}{N}+\frac K{U^2}+\frac1K\right]
 \ll_{f,\psi,\varepsilon}N^{-1/50+\varepsilon}.
\tag{6}
$$

## 也可按互补因子改变两个切点

还有一种等价的余项分拆。对每个 $t\le T$，在原 Möbius 卷积恒等式中使用 $U_t=\lfloor\sqrt{Q/t}\rfloor$ 作为两个切点，代替固定的 $U$。对两个因子都不超过 $U_t$ 的卷积项，$tab\le Q$ 自动成立，剩余类误差仍由 (2) 控制。矩形主项的双 Möbius 界给出 $O_\varepsilon(N^\varepsilon/(\varphi(t)U_t))$。因为

$$
\sum_{t\le T}\frac1{\varphi(t)U_t}\ll_\varepsilon N^\varepsilon\sqrt{T/Q},
$$

该主项的加权平方误差为 $O_\varepsilon(N^\varepsilon KT/Q)$，也是 $O_\varepsilon(N^{-1/50+\varepsilon})$。因而可使用每个 $t$ 对应的分拆，使保留的两个因子均大于 $U_t$。这个分拆与固定 $U$ 再剔除 $tab\le Q$ 的分拆都适用于能量平方根比较。

同一证明可将此分拆的互补因子范围增至 $t\le T'=\lfloor N^{7/25}\rfloor$。此时原长除数 $(n+sp)/t$ 仍远大于 $D=\lfloor N^{49/100}\rfloor$ 和 $U_t$，所以 Möbius 卷积恒等式照常适用。剩余类误差不变，矩形主项的加权平方误差为 $O_\varepsilon(N^\varepsilon KT'/Q)=O_\varepsilon(N^{-1/100+\varepsilon})$。

## 加总后的剩余范围

式 (6) 对最高阶的 $M=N/2$、$N$ 以及其他二进采样层同时有效。对 $|v|\ge N^{19/100}$，用模 $N$ 的 Parseval 可把替换前后的加权能量各压到 $O_\varepsilon(KN^{-19/100+\varepsilon})$。与 (6) 作 Cauchy–Schwarz，该调制范围内每个带符号层级差值改变至多 $O_\varepsilon(N^{-1/200+\varepsilon})$；$O(\log N)$ 个层级可直接加总。

在固定 $U$ 的分拆里，剩余的小互补因子区间满足 $tab>Q$，所以 $k\ll X/Q=O(N^{71/100})$。在随 $t$ 变化的分拆里，两边 $a,b>\lfloor\sqrt{Q/t}\rfloor$，同样自动得到 $tab>Q$。两种分拆都还需估计这些大合成模数与真实短素数及 $(-1)^h$ 的联合相关。完整的最高阶及总的加权趋零仍未证出。以上推导尚未形式化为 Lean。

保留模数分解重数的对数平均后，截断可推进到 $\sqrt N$ 除以对数幂。当一个长因子的互补积较小时，也可进一步剔除它的小因子卷积。[大合成模数中的近平方根区间与长因子](S-FOUR-PRIME-LARGE-PRODUCT-BLOCKS.md)
