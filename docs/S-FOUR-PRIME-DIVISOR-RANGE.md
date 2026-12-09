# 高阶能量差中的中小除数

沿用[高阶二进平移](S-FOUR-PRIME-HIGH-SHELLS.md)中的 $N=30030\cdot2^j$、第二个 bump $f$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$ 和固定的非负光滑窗 $\psi$。在 Dirichlet GRH 下，下文从每个高阶层级中删除至少有一个长变量除数不超过 $N^{7/25}$ 的全部项，这包括其中的长周期项。各层的节省可直接加总。两边除数都超过这个范围时，尚无所需的奇偶相消估计。

## 改变 Ramanujan 截断

取固定的 $1/5<\theta<59/200$，记 $Z=\lfloor N^\theta\rfloor$、$\Delta=59/200-\theta>0$。沿用奇偶适配的截断

$$
\mathcal L_Z(k)=(1-(-1)^k)
  \sum_{\substack{q\le Z\\q\ {\rm odd}}}
  \frac{\mu(q)c_q(k)}{\varphi(q)},
\qquad V_Z(k)=\Lambda(k)-\mathcal L_Z(k).
$$

令 $J_v=\int f(x)e(vx)\,dx$。对 $n$ 为偶数、$n/X$ 在 $\psi$ 的支撑内和 $|v|\le R$，定义

$$
B_Z(n)=\frac1{N\mathfrak S(N)}
  \sum_{m\ {\rm odd}} f(m/N)e(vm/N)V_Z(m)V_Z(n+sm),
\qquad s=\pm1.
$$

增大 $Z$ 后，[逐点替换证明](S-FOUR-PRIME-HIGH-SHELLS.md#在所有二进层级上替换余项)仍成立。两个周期近似相乘时，非零有理频率与整数的距离至少 $(2Z)^{-2}$，且 $N/(2Z)^2\gg R$。混合项由平移窗显式公式和分子 Parseval 给出 $O_f(Z\sqrt{(K+R)/N}(\log(2N))^C)$，奇异级数的截断误差为 $O_\varepsilon(Z^{-1}N^\varepsilon)$。于是归一化的逐点替换误差为

$$
O_{f,\varepsilon}(N^{\theta-79/200+\varepsilon}).
\tag{1}
$$

对 $M_a=15015\cdot2^a$ 写 $T_a(G)=(M_a/N)\sum_{M_a\mid n}\psi(n/X)|G(n)|^2$。由 (1) 和同一个 $O(N^{-3/50+\varepsilon})$ 的内层主弧平方和界，

$$
T_a(\widehat H-B_Z)\ll_{f,\psi,\varepsilon}
N^{-2\Delta+\varepsilon}+N^{-3/50+\varepsilon}
\qquad(1\le a\le j+1).
\tag{2}
$$

这里逐点误差平方乘以 $K$ 的指数是 $2\theta-59/100=-2\Delta$。因此以两个平方根比较时，可用这个 $Z$ 对应的 $B_Z$ 检验最高层平方和是否为 $o(1/\log N)$，而低阶截断项仍有幂节省。

## 短变量在剩余类上的均方

对奇数 $d\le Z$ 和剩余类 $r\bmod d$，记

$$
C_d(r)=\sum_{\substack{m\ {\rm odd}\\m\equiv r\bmod d}}
 f(m/N)e(vm/N)V_Z(m).
$$

有一致界

$$
\sum_{r\bmod d}|C_d(r)|^2
\ll_f N(1+|v|)(\log(2N))^C.
\tag{3}
$$

先对 $\Lambda$ 的部分在单位剩余类上展开字符。对每个模 $d$ 的字符，扣主项后的短素数和绝对值至多为 $O_f(\sqrt{N(1+|v|)}(\log(2N))^C)$，见[光滑扭曲显式公式](S-FOUR-PRIME-DENSE.md#调制二素数差的均方)。在单位剩余类上作字符 Parseval，误差平方和是字符误差平方和除以 $\varphi(d)$。主项为 $(NJ_v/\varphi(d))\mathbf 1_{(r,d)=1}$。非单位类中所有 von Mangoldt 质量只来自 $p\mid d$ 的素数幂，删去 $2$ 的幂也仅损失对数次幂。

再对 $\mathcal L_Z$ 的部分沿 $m\equiv r\bmod d$ 作 Poisson 求和。它在偶数上为零，求和可直接走整个剩余类。把奇偶因子展开成分母 $q\le2Z$ 的既约频率时，只有 $q\mid d$ 的频率有主积分。其余项的 Poisson 频率距离至少为 $N/(2Zd)-|v|\gg N^{1-2\theta}$，故总误差任意幂小。因为 $d\le Z$ 且为奇数，主积分包含全部平方自由的 $q\mid d$，乘积给出

$$
\frac{NJ_v}{d}\sum_{q\mid d}\frac{\mu(q)c_q(r)}{\varphi(q)}
=\frac{NJ_v}{\varphi(d)}\mathbf 1_{(r,d)=1}.
$$

这和 von Mangoldt 部分的主项逐类相消，证明 (3)。

## 删除一边中小的长除数

固定一个高阶层级，记 $M=M_{a-1}$、$Y=X/M\ge K$。对奇数 $y$ 记 $V_Z(y)=\sum_{d\mid y}\nu_Z(d)$，其中 $\nu_Z(d)\ll_\varepsilon N^\varepsilon$ 对 $d\ll X$ 一致。只在 $V_Z(Mh+sm)$ 这一长变量上保留 $d\le Z$，得到的系数记为 $B_{\le Z}(Mh)$。展开长变量后有精确公式

$$
B_{\le Z}(Mh)=\frac1{N\mathfrak S(N)}
 \sum_{\substack{d\le Z\\d\ {\rm odd}}}\nu_Z(d)C_d(-sMh\bmod d).
\tag{4}
$$

对于每个奇数 $d$，映射 $h\mapsto -sMh\bmod d$ 的周期为 $d/(d,M)$，且 $(d,M)$ 不超过固定奇部 $15015$。在 $\psi(h/Y)$ 的支撑中，同一剩余类至多出现 $O_\psi(1+Y/d)$ 次。由 (3)、(4) 和 Minkowski，

$$
\left(\frac1Y\sum_h\psi(h/Y)|B_{\le Z}(Mh)|^2\right)^{1/2}
\ll_{f,\psi,\varepsilon}
 N^{-1/2+\varepsilon}\sqrt{1+|v|}
 \left(\sqrt Z+\frac Z{\sqrt Y}\right).
\tag{5}
$$

记 $B_{>Z}=B_Z-B_{\le Z}$。由除数函数上界，$|B_Z(n)|+|B_{>Z}(n)|\ll_\varepsilon N^\varepsilon$。因此，即使在能量差中的 $(-1)^h$ 外取绝对值，所有至少有一个长变量除数不超过 $Z$ 的项对一个层级的总贡献仍满足

$$
\begin{aligned}
\left|\frac M N\sum_h(-1)^h\psi(h/Y)
 \bigl(|B_Z(Mh)|^2-|B_{>Z}(Mh)|^2\bigr)\right|
 &\ll_{f,\psi,\varepsilon}
 K N^{-1/2+\varepsilon}\sqrt{1+R}
 \left(\sqrt Z+\frac Z{\sqrt Y}\right)\\
 &\ll_{f,\psi,\varepsilon}N^{-\Delta+\varepsilon}.
\end{aligned}
\tag{6}
$$

最后一步用 $Y\ge K$，两项指数分别至多为 $\theta/2-39/200$ 和 $\theta-59/200$。因 $\theta>1/5$，后一项较大。对所有 $O(\log N)$ 个高阶层级求和，只需把对数吸入 $N^\varepsilon$。这个删去步骤在展开平方前完成。若已先按有效周期截断，可仍按此顺序推导，再用[短周期 Poisson 界和大公因子界](S-FOUR-PRIME-HIGH-SHELLS.md#高阶层级里可去掉的除数对)作原有剔除。因而它也覆盖原长周期和中至少有一个 $d,e\le Z$ 的部分。

## 两边都超过截断的剩余和

取 $\theta=7/25$ 时，(6) 为 $O_\varepsilon(N^{-3/200+\varepsilon})$。留下 $d,e>Z$ 的项，长变量系数正好是 $\nu_Z(d)\nu_Z(e)=\mu(d)\mu(e)\log d\log e$。最高阶 $M=N/2$、$Y=2K$，此时有效周期

$$
l=\frac{[d,e]}{([d,e],M)}
\ge\frac{\max(d,e)}{15015}\gg N^{7/25}
$$

远大于 $Y$，所以给定短变量和两个除数后，至多有一个落点。换成互补因子 $t=(Mh+sm)/d$、$u=(Mh+sm')/e$，两个条件写成 $dt-eu=s(m-m')$ 与 $dt-sm=Mh$，且 $t,u\ll X/Z$。剩余问题是这一范围内 $\mu(d)\mu(e)$ 与落点奇偶的联合带符号估计，以及对其他高阶层级的加总。现有字符均方只消去了 (6) 的范围，尚未得到完整的 $o(1/\log N)$。推导尚未形式化为 Lean。

保持 Ramanujan 截断，另行估计大模数漏掉的主项，可以把逐调制的除数门槛推进到 $N^{39/100}$，在硬距离核的调制均方中推进到 $N^{49/100}$。[大除数与调制均方](S-FOUR-PRIME-LARGE-DIVISORS.md)
