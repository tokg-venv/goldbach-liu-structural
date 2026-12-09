# 大合成模数中的近平方根区间与长因子

沿用[合成模数截断](S-FOUR-PRIME-PRODUCT-CUTOFF.md)中的 $N=30030\cdot2^j$、$K=\lfloor N^{1/5}\rfloor$、$X=NK$、$R=\lfloor N^{21/100}\rfloor$、$w_v=(1+|v|)^{-1}$、短素数权重和固定光滑窗 $\psi$。在 Dirichlet GRH 下，合成模数的删除门槛可推进到 $\sqrt N$ 除以固定对数幂。另有一块真正远大于 $\sqrt N$ 的项，可以剔除其中一个长 Möbius 因子的小因子卷积。两项推导在最高阶与其他二进采样模数上都适用。

对于短系数列 $F_v$，记

$$
\mathcal E_M(F)=\frac{M}{N}\sum_h\psi(Mh/X)
  \sum_{|v|\le R}w_v |F_v(Mh)|^2.
$$

最高阶 $M=N/2$ 的奇偶项为 $\mathcal E_N(F)-\mathcal E_{N/2}(F)$。在以下估计里，可先比较两个采样模数的能量平方根，再用同样的比较处理其他层级。

## 合成模数靠近平方根

在固定分拆 $a,b>U=\lfloor N^{11/100}\rfloor$、$t\le T=\lfloor N^{27/100}\rfloor$ 中，将乘积截断改为

$$
Q_A=\left\lfloor \frac{\sqrt N}{(\log(2N))^A}\right\rfloor
$$

其中 $A>0$ 固定。此前的[双 Möbius 乘积截断](S-FOUR-PRIME-PRODUCT-CUTOFF.md#乘积硬截断的双-möbius-尾和)对 $q_0\le Q_A$ 同样成立。其 Perron 截断只用到 $q_0$ 的多项式上界。于是把真素数同余类替换为主项后，归一化的截断块仍为 $O_\varepsilon(N^\varepsilon |J_v|/U)$，$J_v=\int f(x)e(vx)\,dx$。

处理剩余类误差时，保留每个模数的实际重数界。对 $q=tab$，合并后的系数绝对值不超过 $O(\tau_3(q)\log(2N))$，其中 $\tau_3(q)$ 计数有序三因子分解。由于 $\sum_{q\le H}\tau_3(q)\ll H(\log(2H))^2$，分部求和给出

$$
\sum_{q\le Q_A}\tau_3(q)\sqrt{1/q+1/Y}
\ll \left(\sqrt{Q_A}+Q_A/\sqrt Y\right)(\log(2N))^2,
\qquad Y=X/M .
$$

在真素数剩余类的调制均方与 Minkowski 步骤中使用该式，得到被剔除块 $C^{\le Q_A}$ 的加权平方误差

$$
\mathcal E_M(C^{\le Q_A})\ll_{f,\psi,\varepsilon}
 (\log(2N))^{C_0}\frac{KQ_A+Q_A^2}{N}
 +N^\varepsilon\left(\frac K{U^2}+\frac1K\right).
\tag{1}
$$

这里 $C_0$ 与 $A$ 无关。最后一项包括把 $\log(abk)$ 换成 $\log(n/t)$ 的误差。因 $K/U^2\ll N^{-1/50}$，任给固定 $B>0$，可取固定 $A$，使 (1) 为 $O_{f,\psi,B}((\log(2N))^{-B})$。当 $N$ 足够大时，$Q_A>N^{49/100}$。这是对原先剩余大模数区间的一次对数级扩张。

也可使用[随 $t$ 改变的切点](S-FOUR-PRIME-PRODUCT-CUTOFF.md#也可按互补因子改变两个切点)，现在取 $U_t=\lfloor\sqrt{Q_A/t}\rfloor$。对 $t\le N^{7/25}$，矩形主项给出加权平方误差 $O_\varepsilon(N^\varepsilon KN^{7/25}/Q_A)$，仍有幂节省。剩余类误差沿用 (1)。于是可把这一分拆的两侧同时限制为 $a,b>U_t$。

## 一个大因子的互补积较小

现在考察 $tab>Q_A$ 的余项，采用上述 $U_t$，或保留原固定 $U$。令

$$
L=\lfloor N^{27/100}\rfloor,\qquad W=\lfloor N^{11/100}\rfloor.
$$

先取 $r=t b k\le L$ 的一侧，短素数条件为 $a r=n+sp$。在 $n\asymp X$ 的支撑内，$a\gg X/L\gg N^{93/100}$。因此 $a$ 的旧切点、$tab>Q_A$ 和原长除数切点都自动满足。其余条件只限制 $t,b,k$。对称情形 $t a k\le L$ 没有交叠，因为

$$
(t b k)(t a k)=(n+sp)tk\gg X\gg L^2.
$$

写 $A_W=\mu\mathbf1_{[1,W]}$、$C_W=\mu\mathbf1_{(W,\infty)}$。在 $a\gg X/L$ 上，恒等式

$$
\mu=2A_W-A_W*A_W*\mathbf1+C_W*C_W*\mathbf1
$$

的 $2A_W(a)$ 为零。下面估计 $A_W*A_W*\mathbf1$ 在这一块的贡献。写 $a=c_1c_2\ell$，$c_1,c_2\le W$。此时真实短素数满足

$$
p\equiv-sn\pmod{r c_1c_2},\qquad
r c_1c_2\le L W^2\le N^{49/100}.
$$

虽然原模数 $tab$ 至少为 $a\gg N^{93/100}$，这个展开后的素数模数回到了可处理的范围。可以先作该展开，再用先前的界剔除大平方因子或大公因子项。

### 剩余类误差和主项

固定展开后的模数 $q'=r c_1c_2$，其外部系数由至多五因子分解的重数控制。把 $\log(abk)$ 换成 $\log(n/t)$，点态误差为 $O_\varepsilon(N^\varepsilon/K)$。用[短素数的加权字符均方](S-FOUR-PRIME-TWO-FACTORS.md#短素数的剩余类误差)，同模数先合并，再对 $q'$ 用 Minkowski。若 $Q_0=L W^2$，归一化后非主项的平方误差为

$$
O_\varepsilon\left(N^\varepsilon\frac{KQ_0+Q_0^2}{N}\right).
$$

对固定 $r$，将真素数和换为主项后出现

$$
\sum_{c_1,c_2\le W}
 \frac{\mu(c_1)\mu(c_2)}{\varphi(r c_1c_2)}
 \mathbf1_{(r c_1c_2,n)=1}.
$$

用[矩形截断的双 Möbius 主项界](S-FOUR-PRIME-TWO-FACTORS.md#主项中的双-möbius-相消)，这个和为 $O_\varepsilon(N^\varepsilon/(W\varphi(r)))$。额外的外层因子 $\mu(b)$ 可取绝对值。按 $r=t b k$ 加总的重数是 $\tau_3(r)$，故 $\sum_{r\le L}\tau_3(r)/\varphi(r)\ll_\varepsilon N^\varepsilon$。主项归一化后的总幅度为 $O_\varepsilon(N^\varepsilon|J_v|/W)$。连同非主项以及对数权重误差，替换的平方误差为

$$
O_{f,\psi,\varepsilon}\left(
 N^\varepsilon\left[\frac{KQ_0+Q_0^2}{N}
 +\frac{K}{W^2}+\frac1K\right]\right)
=O_{f,\psi,\varepsilon}(N^{-1/50+\varepsilon}).
\tag{2}
$$

因此在 $t b k\le L$ 时，可把 $\mu(a)$ 换成
$(C_W*C_W*\mathbf1)(a)$，只留下 $a=c_1c_2\ell$ 且 $c_1,c_2>W$ 的项。在 $t a k\le L$ 时对 $\mu(b)$ 作同样处理。

## 最高阶的符号与加总

在最高阶 $M=N/2$，所求差值仍是

$$
\frac12\sum_h(-1)^h\psi(h/(2K))
  \sum_{|v|\le R}w_v |F_v(Mh)|^2 .
$$

(1)、(2) 都对 $M$ 与 $2M$ 的采样能量成立，且一致适用于所有高阶层级。可在能量平方根比较中作以上替换。对于 (2)，若仅取 $|v|\ge N^{19/100}$，原系数和替换后系数的能量分别由模 $N$ 的 Parseval 控制为 $O_\varepsilon(KN^{-19/100+\varepsilon})$。于是相应带符号层级差值的改变为 $O_\varepsilon(N^{-1/200+\varepsilon})$，对所有高阶层级加总也有幂节省。

展开最高阶的平方时，令 $q=tab$、$q'=t'a'b'$，两条约束合并为

$$
qk-q'k'=s(p-p'),\qquad M\mid qk-sp,\qquad M=N/2.
$$

对应的奇偶权恰为 $e((qk-sp)/(2M))$，调制求和的核为
$\sum_{|v|\le R}w_v e(v(p-p')/N)$。例如 $t=t'=k=k'=1$、四个 Möbius 因子均在 $N^{3/5}$ 的固定倍数区间时，仍可能满足这些条件。此时两个互补积都超过 $L$，新估计没有覆盖这个区间。

其余仍包含 $t a k,t b k>L$ 的区间，以及上述很长因子拆分后留下的双长因子项。现有界尚未证明这些项与真素数及 $(-1)^h$ 的联合相消。最高阶和总的加权趋零仍未闭合，推导尚未形式化为 Lean。

也可以直接将奇偶差展开成二进高导子字符的 Fourier 积分。这给出一段主弧上的带符号幂节省。[用二进高导子字符处理奇偶差](S-FOUR-PRIME-DYADIC-CHARACTERS.md)
