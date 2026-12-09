# 平衡 CRT 误差的自然频率壳

沿用[非零 CRT 频率](S-FOUR-PRIME-BALANCED-NONZERO.md)的差分平方和。取 $M=N/2$、$K\asymp N^{1/5}$、$G=N^{2/25}$、$T=N^{9/25}$、$D=N^{21/25}$、$Q=N^{2/3}$、$C=N^{1/3}$。写 $b=(d,d')$、$d=b d_1$、$d'=b d_2$、$L=[d,d']=b d_1d_2$，保留 $G\ll b\le N^{9/100}$、$(d_1,d_2)=1$、$(q,q',b)=1$ 以及 $|q-q'|>N^{2/5}$。以下均为未归一化估计。

固定一个光滑壳函数 $\Phi\in C_c^\infty(\{v:1/2\le |v|\le2\})$，在 Poisson 展开中乘 $\Phi(K\nu/L)$。这一步同时覆盖与 $1/K$ 可比的一段正负频率。

## 在同一个核内联合求和

取 $\check\Phi(u)=\int\Phi(v)\mathrm e(uv)\,dv$。将 Poisson 和 CRT 相位一起求和，精确得到

$$
\frac1L\sum_{\nu\in\mathbb Z}\Phi(K\nu/L)\mathrm e(\nu(h_0-y)/L)
=\frac1K\sum_{h\equiv h_0\bmod L}\check\Phi((h-y)/K).
\tag{1}
$$

$y$ 是原 Poisson 积分变量，满足 $y\asymp K$。右侧只需保留 $|h|\ll K N^\epsilon$，其余由 $\check\Phi$ 的任意幂衰减剔除。在保留范围内，每个 CRT 类至多有一个 $h$。这条等式适用于依赖 $d,d'$ 的频率壳，也保留了两个长 Möbius 权和步长的符号。

在固定 $h,b$ 和两个步长后，短整数各在模 $b$ 的一个类内。对每个短整数，长除数可按 $M(h+r)+sx$ 或 $M(h+r')+sx'$ 的除数来数，只损失 $N^\varepsilon$。因此从 (1) 直接得到全壳的几何界 $O_\varepsilon(N^{2+\varepsilon}K/G)=O_\varepsilon(N^{53/25+\varepsilon})$。这避免了把逐频率上界乘以约 $L/K$ 个频率。到目标仍需严格超过 $N^{6/25}$ 的节省。

也可以直接在 (1) 中平滑两个 $t$ 的截断，过渡宽度取 $\Delta T=T N^{-1/4}$。对每个固定的 $(d,d',x,x',r,r')$，一次边界变化使 $y$ 积分的改动长度至多为 $O(D\Delta T/M)=O(K N^{-1/4})$。核的上界为 $O(1/K)$，稀疏的 $h$ 仍按上一段计数，故整个壳的平滑误差为 $O_\varepsilon(N^{187/100+\varepsilon})$。以下采用这个平滑的互补因子窗，记为 $\chi_T$。

## 一侧短相位退化的自然壳

以下取 $d_1\mid\nu$、$(q,b)=1$、$|w|\le N^{1/20}$，其中 $w$ 是短变量的调制。允许 $q'$ 和 $b$ 有公因子；交换两侧得到对应的另一域。因为 $b\ll K$，自然壳内没有非零的 $d_1d_2\mid\nu$，所以下面确实是单侧退化的高频。这里在 Dirichlet GRH 下证明该子域为

$$
O_\varepsilon(N^{47/25-1/600+\varepsilon}).
\tag{2}
$$

令 $\nu=d_1 k$。由右侧的采样同余，两个壳相位合为

$$
\mathrm e(\nu(h_0-y)/L)
=\mathrm e\!\left(-k(y+r'+s\overline M x')/d'\right).
\tag{3}
$$

$\overline M$ 在此取模 $d'$ 的逆。这里壳函数 $\Phi(Kk/d')$ 和 (3) 都与 $d$ 无关。频率长度为 $O(D/K)$。左侧唯一留下的采样限制是 $x\equiv x'-sM(r-r')\pmod b$。

### 对退化侧作进程积分

只把左侧 $c$ 区间的端点改为宽度 $H_c=C N^{-29/120}=N^{11/120}$ 的平滑过渡，满足 $H_c/b\gg N^{1/600}$。这个替换在壳上可直接计数。将频率和限制到 $\nu=d_1 k$ 后，(1) 变成

$$
\frac1{d_1 K}\sum_{h\equiv h_0\bmod d'}\check\Phi((h-y)/K).
\tag{4}
$$

固定 $b,d',h$，右短整数在模 $d'$ 的类中，有 $O(N/D)$ 个。固定左 $q$，边界上的 $c$ 在模 $b$ 的一个类中，至多 $O(H_c/b)$ 个，因为 $(q,b)=1$。对 $d\asymp D$ 的倍数 $b$ 求和，(4) 的 $1/d_1$ 恰好抵消这部分选择数的量级。于是按 $b,d',h,q$ 加总，平滑误差为

$$
O_\varepsilon(N^\varepsilon K N Q H_c/G)
=O_\varepsilon(N^{1127/600+\varepsilon}).
\tag{5}
$$

在左侧短相位已退化且 $c$ 平滑后，$c$ 的进程和可换成连续积分乘 $1/b$，误差为任意幂小。若另有与 $30030$ 互素的短整数限制，先分到其单位类，再乘相应的固定密度。这个替换对 $d,y,r,q,w$ 一致，因为平滑后的 $c$ 窗最短尺度至少为 $H_c$。例如调制的尺度 $N/((1+|w|)q)$ 与 $t$ 截断的尺度 $D\Delta T/q$ 都远大于 $H_c$。对步长 $b$ 的进程作 Poisson 后，$b/H_c\ll N^{-1/600}$ 给出任意幂节省。连续积分因此与左短变量的所选剩余类无关。

远离对角的 $q,q'$ 指示可以照[原非零频率展开](S-FOUR-PRIME-BALANCED-NONZERO.md#分离-poisson-相位)在 $q-q'$ 上作有限 Fourier 分离，代价为对数。也可以在左积分替换之前直接保留这个指示作绝对计数。接下来所用的界对分离出的短因子系数一致。

### 对长 Möbius 权和步长同时取节省

令

$$
F_{d,y}(x)=f(x/N)\mathrm e(w x/N)\chi_T((My+sx)/d).
$$

保留左侧差分 $\sum_r\sigma_r F_{d,y}(qc-s\rho_d(r))$。由于 $\rho_d(-r)=-\rho_d(r)$，配对 $r$ 和 $-r$ 后是第二差分。低调制上限和 $\Delta T$ 给出

$$
\left|\partial_x^j F_{d,y}(x)\right|\ll_j N^{-19j/20}
\quad (j=0,1,2),
\qquad
\left|\frac{F_{d,y}(x+s\rho_d)+F_{d,y}(x-s\rho_d)}2-F_{d,y}(x)\right|
\ll N^{-11/50}.
\tag{6}
$$

对固定 $r$，按 $k_d(r)=30030\,\operatorname{nint}(Mr/(30030d))$ 的取值把 $d$ 分成 $O(1+|r|N^{4/25})$ 个区间，至多 $O(N^{1/5})$ 个。在每个区间，$\rho_d(r)=d k_d(r)-Mr$ 是仿射函数。式 (6) 中第二差分在该区间的总变差同样为 $O(N^{-11/50})$。具体用二阶 Taylor 积分式，考察 $\rho_d^2\partial_x^2F_{d,y}(x+\vartheta s\rho_d)$（$|\vartheta|\le1$）。各项中的 $\rho_d^2/d^j$ 具有与其上界同量级的变差。短窗的自变量在这个区间只变动 $O(D)$，而 $t$ 窗的自变量具有

$$
\frac{My+sx-\vartheta Mr}{d}+\vartheta k_d(r)
$$

的形式，故随 $d$ 单调。对缩放的平滑窗及其前两阶导数取变差即得所需的估计。对 $c$ 积分和对 $q$ 求和，只乘上相应的短变量总长度与重数。

由于 $\mu(d)$ 只支撑平方自由数，固定 $b,d'$ 后，写 $d=b d_1$，左长权可写成 $\mu(b)\mu(d_1)$，并保留 $(d_1,b d_2 M)=1$。在 Dirichlet GRH 下，模 $b d_2 M$ 的主字符限制及多项式高度的 Perron 扭曲满足

$$
\sum_{d_1\in I}\mu(d_1)\mathbf1_{(d_1,bd_2M)=1}d_1^{-z}
\ll_\varepsilon N^\varepsilon(D/b)^{1/2},
\qquad I\subset\{d_1\asymp D/b\},\quad \Re z\ge0 .
$$

这里使用[调制 Möbius 估计中的同一个 $1/L$ 界](S-FOUR-PRIME-COMPLEMENTARY-DIVISORS.md#移动窗里的调制-möbius-均方)。对各区间作 Perron，把积分线移至 $\Re s=1/2+\epsilon$，分母为 $L(s+z,\chi_0)$，多项式大小的模数及高度均可吸收到 $N^\varepsilon$。再用 (6) 的变差分部求和。因 $N^{1/5}N^{-11/50}=N^{-1/50}$，左侧长和连同短因子积分及步长差的总界为

$$
\ll_\varepsilon N^{\varepsilon-1/50}\frac{N}{b}\sqrt{\frac D b}.
\tag{7}
$$

长对数以及 $D/d$ 的归一化因子都可放进同一分部求和。

右侧对 $d'$ 的短整数作有限 Parseval。固定 $r'$ 时，设 $a_{r'}(x')$ 含短权以及 $F_{d',y}(x'-s\rho_{d'}(r'))$，忽略无关的 q 侧分离模态。由 (3) 还需乘 $\mathrm e(-k r'/d')$。对 $r'$ 和 $-r'$ 配对，两个短幅值的第二差分为 $O_\varepsilon(N^{-11/50+\varepsilon})$，第一差分为 $O_\varepsilon(N^{-11/100+\varepsilon})$。相位的第一和第二差分别为 $O(|r'|/K)$ 和 $O((|r'|/K)^2)$，而 $|r'|/K\ll N^{-4/25}$。将完整的第二差分拆成幅值第二差、相位第一差乘幅值第一差及相位第二差三项。每项对 $k$ 使用 Cauchy–Schwarz 和模 $d'$ 的 Parseval。长度 $N$ 的短整数在模 $d'$ 下每类至多有 $O(1+N/D)$ 个，任何逐点大小 $O_\varepsilon(N^\varepsilon)$ 的系数列的 Fourier 平方和至多为 $O_\varepsilon(N^{2+\varepsilon})$。故右侧的 $k$ 壳绝对和至多为

$$
\ll_\varepsilon N^{1-11/50+\varepsilon}\sqrt{D/K}.
\tag{8}
$$

最后乘 $1/L\asymp b/D^2$，对 $d'$ 求和计 $O(D/b)$，积分长度为 $O(K)$。将 (7)、(8) 相乘并用 $\sum_{b\gg G}b^{-3/2}\ll G^{-1/2}$，得连续进程部分为

$$
O_\varepsilon\!\left(N^\varepsilon N^2\sqrt K\,G^{-1/2} N^{-6/25}\right)
=O_\varepsilon(N^{91/50+\varepsilon}).
$$

连同互补因子和短因子平滑误差，得到 (2)。这个估计保留了 $\mu(d)\mu(d')$。其中左侧使用 Möbius 相消，右侧使用保留步长相位的第二差分。

## 剩余估计

自然壳的主体仍是 $d_1\nmid\nu$ 且 $d_2\nmid\nu$。在该域，两个短相位都随另一侧的长除数变化，(3) 中长除数的分离不再成立。单侧退化中高短调制及退化侧 $(q,b)>1$ 的情形也仍需处理。式 (1) 把整个自然壳限制到同一个 $O(K)$ 物理尺度，给出保留两个长权及步长差的精确联合核。完整目标仍需在这个核上对两个活动的逆元相位和远离对角的 $q,q'$ 作进一步估计。本文只闭合了 (2) 的子域，完整自然壳的 $O(N^{47/25-\eta})$ 尚未证出。以上推导尚未形式化为 Lean。

双活动相位也可按既约分母投影成同一个落点上的两个 Ramanujan 权。低短调制下，若两侧分母适中，或一侧分母较小，已取得目标幂节省。[Ramanujan 投影与剩余分母范围](S-FOUR-PRIME-NATURAL-SHELL-RAMANUJAN.md)
