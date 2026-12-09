# 大除数与调制均方

沿用[高阶能量差中的中小除数](S-FOUR-PRIME-DIVISOR-RANGE.md)的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、第二个 bump $f$ 及非负光滑窗 $\psi$。在 Dirichlet GRH 下，可把原来 $N^{7/25}$ 的除数门槛进一步提高。逐调制的平方根比较允许取到 $N^{39/100}$。按硬距离核实际需要的 Fourier 权重在调制上取均方，门槛可提高到 $N^{49/100}$。两边除数都在新门槛以上时，仍需证明带符号的相关估计。

## 保持 Ramanujan 截断，扩大长除数范围

保持截断 $Z=\lfloor N^{7/25}\rfloor$、短变量权 $f(m/N)e(vm/N)V_Z(m)$ 和长变量除数系数 $\nu_Z(d)$ 不变。只把长变量的除数切分点改为 $D>Z$，取 $D\le N^{49/100}$。对奇数 $d\le D$，写

$$
C_d(r;v)=\sum_{\substack{m\ {\rm odd}\\m\equiv r\bmod d}}
 f(m/N)e(vm/N)V_Z(m),\qquad J_v=\int f(u)e(vu)\,du .
$$

与原来 $d\le Z$ 的情形相比，这时周期近似只有 $q\mid d$ 且 $q\le Z$ 的主积分。对 $q\nmid d$ 的既约频率作 Poisson 求和，频率距离至少 $N/(2Zd)-|v|\gg N^{23/100}$，仍有任意幂节省。故

$$
C_d(r;v)=C_d^\circ(r;v)
 +\frac{NJ_v}{d}\sum_{\substack{q\mid d\\q>Z}}\frac{\mu(q)c_q(r)}{\varphi(q)} .
\tag{1}
$$

这里 $C_d^\circ$ 是短素数和扣除其完整的同余类主项后的误差，加上任意幂小的 Poisson 尾项。奇数条件和非单位类中的素数幂沿用[剩余类主项的计算](S-FOUR-PRIME-DIVISOR-RANGE.md#短变量在剩余类上的均方)。

设 $n=Mh$，$M=M_{a-1}$、$Y=X/M\ge K$。限制长变量除数到 $d\le D$ 时，

$$
B_{\le D,v}(Mh)=\frac1{N\mathfrak S(N)}
  \sum_{\substack{d\le D\\d\ {\rm odd}}}\nu_Z(d)C_d(-sMh;v).
$$

把 (1) 的确定性主项按 $q$ 先求和。由 $|\nu_Z(d)|\ll(\log(2N))^C$ 以及 $c_q(-sMh)=c_q(Mh)$，它在 $B_{\le D,v}$ 中的贡献至多为

$$
\ll_f |J_v|(\log(2N))^{C+1}
 \sum_{q>Z}\frac{\mu(q)^2|c_q(Mh)|}{q\varphi(q)}
\ll_{f,\varepsilon} |J_v| Z^{-1}N^\varepsilon .
\tag{2}
$$

最后一步用 $1/q\le1/\varphi(q)$，再用奇异级数的绝对截尾界。界 (2) 对每个落点分别成立，未用到一个剩余类要有多个落点。

## 逐调制的大除数归约

对 $C_d^\circ$，原来的字符 Parseval 给出 $\sum_{r\bmod d}|C_d^\circ(r;v)|^2\ll_f N(1+|v|)(\log(2N))^C$，对 $d\le D$ 同样成立。因为 $d$ 为奇数，$(M,d)\le15015$。当 $h$ 落在 $\psi(h/Y)$ 的支撑中，$-sMh\bmod d$ 的每个值至多出现 $O_\psi(1+Y/d)$ 次，故由 Minkowski 和 (2)，

$$
\left(\frac1Y\sum_h\psi(h/Y)|B_{\le D,v}(Mh)|^2\right)^{1/2}
\ll_{f,\psi,\varepsilon}
N^\varepsilon\left(
N^{-1/2}\sqrt{1+|v|}\bigl(\sqrt D+D/\sqrt Y\bigr)
 + |J_v|/Z\right).
\tag{3}
$$

乘上 $K$ 后的平方就是原来的层级能量归一化，因为 $M/N=K/Y$。对所有 $|v|\le R$，取 $D=\lfloor N^{39/100}\rfloor$，这部分平方和至多为 $O_\varepsilon(N^{-1/100+\varepsilon})$。支配项是 $(1+R)D^2/N$。同一估计适用于任何二进采样模数 $M_a$，以及定义各层差值时使用的 $M_{a-1}$。

因此可在平方根意义下用 $B_{>D,v}=B_{Z,v}-B_{\le D,v}$ 代替 $B_{Z,v}$。旧的[圆法余项替换](S-FOUR-PRIME-DIVISOR-RANGE.md#改变-ramanujan-截断)依然使用 $Z$。最高层能量和低阶截点能量分别比较平方根，低阶截点有幂节省。于是原高阶总和的逐调制 $o(1/\log N)$ 目标等价于仅保留 $d,e>N^{39/100}$ 后的同一目标。这里用的是能量范数的比较，两边混合项的逐层绝对贡献没有由 (3) 单独估计到幂小。

## 对调制也作均方

硬距离指示函数经平滑后的 Fourier 系数绝对值至多为 $C/(1+|v|)$。记 $w_v=(1+|v|)^{-1}$。对每个模 $d\le D$ 的字符 $\chi$，令 $E_\chi(v)$ 为加权短素数和扣除主字符积分后的差。Dirichlet GRH 给出

$$
\sum_{|v|\le R}w_v |E_\chi(v)|^2 \ll_f N(\log(2N))^C.
\tag{4}
$$

为证明 (4)，先考察一个二进带 $V\le |v|<2V$，零调制可并入 $V=1$。在短变量显式公式中只保留 $|\gamma|\le C_f(1+V)$ 的零点。其余零点对积分反复分部积分，因 $f$ 的支撑离零有正距离，$v$ 的导数项可由 $\gamma$ 的相位导数吸收。尾项对每个 $v$ 为 $O_{f,A}(\sqrt N(1+V)^{-A}(\log(2N))^C)$。对保留的零点，显式公式写成 $\sqrt N$ 乘以下函数在整数 $v$ 处的 Fourier 系数（差一个频率符号）：

$$
G(u)=f(u)u^{-1/2}\sum_{|\gamma|\le C_f(1+V)} N^{i\gamma}u^{i\gamma}.
$$

$f$ 的支撑在 $(0,1)$，可以用圆周上的 Parseval。$\int|G|^2$ 展开后，零点对的核为 $\int |f(u)|^2u^{-1+i(\gamma-\gamma')}\,du$，在 $\log u$ 中分部积分得 $O_f((1+|\gamma-\gamma'|)^{-2})$。将零点按虚部单位区间分组，每区间有 $O(\log(2N))$ 个零点。可求和卷积界给出 $\int|G|^2\ll_f (1+V)(\log(2N))^2$。所以该带的未加权平方和为 $O_f(N(1+V)(\log(2N))^C)$。乘上 $O((1+V)^{-1})$ 再对二进带求和即得 (4)。降导子和平凡零点误差仍可吸入对数界。

对 $C_d^\circ$ 先在剩余类上用字符 Parseval，再用 (4)，得到

$$
\sum_{|v|\le R}w_v\sum_{r\bmod d}|C_d^\circ(r;v)|^2
\ll_f N(\log(2N))^C.
$$

重复 (3) 的取样与 Minkowski 步骤，现得

$$
\left(\frac1Y\sum_h\psi(h/Y)\sum_{|v|\le R}w_v
       |B_{\le D,v}(Mh)|^2\right)^{1/2}
\ll_{f,\psi,\varepsilon}N^\varepsilon
\left(N^{-1/2}(\sqrt D+D/\sqrt Y)+Z^{-1}\right).
\tag{5}
$$

这里 (2) 的调制平方和用到 $\sum_v w_v|J_v|^2\ll_f1$。乘上 $K$ 后的平方上界为

$$
O_{f,\psi,\varepsilon}\!\left(
 N^\varepsilon\left(\frac{KD+D^2}{N}+\frac K{Z^2}\right)\right).
\tag{6}
$$

取 $D=\lfloor N^{49/100}\rfloor$，(6) 为 $O(N^{-1/50+\varepsilon})$，在所有二进采样模数上成立。若要求长除数的混合项在每一层直接有绝对幂节省，可取 $D=\lfloor N^{39/100}\rfloor$。此时用 (5)、$|B_{Z,v}|+|B_{>D,v}|\ll_\varepsilon N^\varepsilon$ 和 $\sum_{|v|\le R}w_v\ll\log(2N)$，该层的加权贡献为 $O(N^{-1/100+\varepsilon})$，对全部高阶层级加总仍有幂节省。

若按二进带 $V\le |v|<2V$ 切分调制，可将这个直接删去的门槛再随 $V$ 增大。固定 $n$ 时，$B_{Z,v}(n)$ 和 $B_{>D,v}(n)$ 都是一个模 $N$ 的 Fourier 变换，短变量支撑在长度小于 $N$ 的区间里。由除数函数界，未归一化的每个短变量系数为 $O_{f,\varepsilon}(N^\varepsilon)$，故 Parseval 给出 $\sum_{v\bmod N}(|B_{Z,v}(n)|^2+|B_{>D,v}(n)|^2)\ll_{f,\varepsilon}N^\varepsilon$。因此该频带的两个能量各至多为 $O(KN^\varepsilon/V)$。用它和 (6) 作 Cauchy–Schwarz，对这个频带的带符号能量差，删去至少有一边除数不超过

$$
D(V)=\left\lfloor\min\bigl(N^{49/100},\,N^{39/100}\sqrt V\bigr)\right\rfloor
$$

的全部项，误差为 $O(N^{-1/100+\varepsilon})$。确实在每层该误差至多为

$$
O_{f,\psi,\varepsilon}\!\left(
N^\varepsilon\sqrt{K/V}\,
\sqrt{(KD(V)+D(V)^2)/N+K/Z^2}\right).
$$

零调制并入 $V=1$。这个变动门槛给出逐频带、逐高阶层的直接估计，两种二进求和均可吸收入 $N^\varepsilon$。同一个 Parseval 界也允许无条件剔除 $|v|\ge KN^\eta$ 的调制，即该范围的 $B$ 加权能量至多为 $O_\varepsilon(N^{-\eta+\varepsilon})$，适用于固定的长除数门槛。

## 硬距离段所需的剩余估计

在[距离核的 Fourier 收缩](S-FOUR-PRIME-DENSE.md#由二素数均方得到硬距离段)里，对每个 $v$ 的移位配对用 Cauchy–Schwarz，原倍增族上只需证明加权平方和

$$
\sum_{|v|\le R} w_v \sum_{L\le h<2K}|E_{s,v}(N,h)|^2=o(1)
$$

对两个 $s$ 成立。它不要求对每个调制分别达到 $o(1/\log N)$。由 (6) 和旧余项替换，以下是一个充分条件，取 $D=\lfloor N^{49/100}\rfloor$：

$$
\sum_{|v|\le R} w_v\sum_h\psi(h/K)\,|B_{>D,v}(Nh)|^2=o(1).
\tag{7}
$$

在对应的高阶带符号总和里，低阶能量项在取平方根意义下仍可删去，因此 (7) 也可改写成剩余高阶带符号总和的加权趋零。现在两边长除数均大于 $N^{49/100}$，其互补因子不超过 $O(N^{71/100})$，系数仍是 $\mu(d)\mu(e)\log d\log e$。这个剩余范围没有得到 (7)，逐调制的剩余 $o(1/\log N)$ 也尚未证明。以上推导尚未形式化为 Lean。

小互补因子一侧的短周期模型可用 Möbius 调制均方去掉，并可剔除两个完整长变量具有大公因子的项。[小互补因子上的 Möbius 和](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md)
