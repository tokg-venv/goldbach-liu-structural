# r/hex/b/report.md — 从 Hexagon AI 稿提炼可迁移机制：对 (S) 的启发（task-31）

**日期**：2026-11-24 **负责人**：hex-b **任务**：从 `falsify/hexagon.txt`（Hexagon 2611.00788v1，4 页 AI 稿）提取思想，评估能否用于攻 (S)。
**必读已读**：falsify/hexagon.txt（264 行全文）、技术报告 §4（带限坍缩定理）、prove/report.md、rig/s3/report.md；另对照 audit/a、audit/b、rig/r2、技术报告附录 B。
**口径纪律**：全部数值使用 **论文口径** g_194 = g_prim + e_chi（读 rig/s3/op.npz，即 audit/a 的实现），未使用 ll_core.g_chi、未使用 L'/L 的 Dirichlet 级数、未使用 ll_kernel.batch_PN。
**代码**：`r/hex/b/freq_map.py`、`freq_map2.py`、`freq_map3.py`、`bandlimited.py`、`dft_band.py`、`dft_band2.py`、`final_exp.py`、`bilinear_scan.py`、`debugD.py`、`debugD2.py`。
**分级**：【已证】= 可写出证明链（含引用）；【数值】= N=194 离散算子（α=0.06, β=1/8, T=10, dt=0.03）上的受控计算；【推测】= 明确标注为判断。

---

## 0. 结论先行（价值判断先给）

1. **【结论】Hexagon 的机制确实可以"迁移"，但它天然只能给 (R) 类估计，结构上给不出 (S) 所需的 c_0 > 0。** 核心一句话：
   该机制的可证明输出形如
   $$\|T_N\|\ \gtrsim\ \frac{H^{3/2}}{M\sqrt N}=\frac{z^{u/2-1}}{\sqrt N},\qquad z=(\log N)^d,\ H=z^u,\ M=zH,$$
   即 $\sqrt N\|T_N\|\gtrsim(\log N)^{d(u/2-1)}$——**这正好是 (R) 的尺度**（(R) 只要 $\sqrt N\|T_N\|\gtrsim(\log N)^{3/2}$）。而 (S) 要求 $\sqrt N\|T_N\|\ge c_0\sqrt N$，比它大 $\sqrt N$ 的**多项式**因子，任何参数选择都补不上。
   量化上限【已证·modulo 两个 O(1) 与 §2.2 的 Poincaré 下界】：在 Hexagon 自身的构造参数下（支撑约束 $H\le M\le N/20$ 与 Maier 结构 $H/M=1/z$）得
   $$\|T_N\|\ \lesssim\ \frac{H}{M}\sqrt{\frac{H}{N}}\ \le\ \frac{1}{z\sqrt{20}}\ \xrightarrow[N\to\infty]{}\ 0 .$$
   所以这条线的渐近极限是 $O(1/(\log N)^d)$，**不是** $c_0$。
   （**警告**：这个上限只对"Maier 结构 $H/M=1/z$"的构造成立。若允许 $H\sim M\sim N/20$ 而仍能取到 $|B_N|=\Theta(H)$，则上限变成 $\sqrt{M/N}\le1/\sqrt{20}$，不再是零——但那需要"双位移相关是窗口质量的常数倍"，属奇偶障碍禁止的类型，见 §2.2。）

2. **对问题 ① 的回答：存在——而且不需要新构造，Hexagon 的 $(v_g,v_f)$ 就是。** 一般原理是"**频率失谐（frequency detuning）**"：$D$ 与 $K$ 在频率上都是（近）对角的，$P$ 的非对角部分只在位移频率 $\Delta=\log(m/n)$（$m\equiv\pm n \bmod N$）处有值。选一对 $\tau$-支撑错开的测试函数即可让 $\langle D\rangle,\langle K\rangle\to0$ 而 $\langle P\rangle\ne0$。
   **N=194 数值实例**（L² 归一化双线性商，Hann 窗白化基）：$\tau_u=-6.40,\ \tau_v=-4.70$ 时
   $$\langle P u,v\rangle=+0.183,\ \langle D u,v\rangle=-0.0012,\ \langle K u,v\rangle=-0.0080,\ \Rightarrow\ \langle T u,v\rangle=+0.192 .$$
   即"模型项抵消 96%、算术项留下"确实实现，且**不碰 L-零点**（$K$ 显式、$D$ 对角、$P$ 走特征正交性）。**但它只有 0.19，且没有随 N 增长的机制**（见第 2 节的普适上界）。

3. **对问题 ② 的回答：不能。带限坍缩与"位移差"是同一枚硬币的两面，互斥而非可组合。**
   【已证 + 数值】带限（$e^\Xi<N/2$）时 $\langle Th,h\rangle=-\langle Kh,h\rangle$，而 $K$ 在带限子空间上的压缩**数值极小**：
   正交 DFT 带限子空间（酉基，严格）上 $\max|\mathrm{eig}(T_{\rm bl})|=1.3\times10^{-2}\ (\Xi=2)\to4.8\times10^{-2}\ (\Xi=4.4)$，$K_{\rm bl}$ 为 $[-0.17,0.15]$；
   在 7 维"连续严格带限"粗基（$\psi$ 紧支撑于 $|\tau|\le4.2$）上坍缩 $\|P-D\|/\|D\|=3.2\times10^{-4}$、$\max|\mathrm{eig}(T_{\rm bl})|=7.1\times10^{-5}$。
   **概念原因**：$T_N$ 的设计目的就是**消灭光滑/带限部分**（$K_N$ 是减掉的连续模型）；$T_N$ 的范数全部由**频带边缘** $|\tau|\gtrsim\log(N/2)$ 承担（rig/s3：顶特征向量 96% 能量在 span{A_χ}，91% 在 $|\xi|>\log 97$）。位移差 $m\equiv\pm n$ **恰恰就是**带限坍缩中被扔掉的非带限修正项。所以"既带限、又有位移差"是矛盾要求。

4. **找不到把 Hexagon 机制升级到 (S) 的路。** 明确说：**找不到**。原因不是技术细节，而是 (i) 该机制的可证输出被 $\sqrt N$ 分母锁死（第 1 条），(ii) 若想突破就必须证明"双位移相关 $B_N=\Theta(H)$ 在 $M\sim N/20$ 尺度成立"，这是**奇偶障碍（parity）**禁止的类型（它要求以常数比例数出素数，sieve 做不到）；(iii) 唯一能证明 $B_N\gg H$ 的 Maier/Buchstab 机制自带 $H/M=1/z$ 的损失，正好把输出压回 $1/z$。

5. **给团队的实际建议**：这条线的正确用法是**作为 (R) 的“机制级”证据**（task-30 正在核验 Hexagon 的 Maier 部分），**不要**再把算力花在"用位移差造 (S) 的 c_0"上。要打 (S)，仍只能回到 48 维 span{A_χ} 的集体对齐（prove/report §2、atk/a、rig/s3 §3.3），或者接受一个**新定理方向**：证明"任何频率失谐对的输出 $\lesssim\mathrm{polylog}/\sqrt N$"——把这条不可能性定理化（见 §4 的下一步 3）。

---

## 1. 机制抽象：Hexagon 到底在做什么

### 1.1 它的三层结构（逐行读出的）

1. **双位移**：$B_N(b)=\sum_{(m,N)=1}\Lambda(m)b(m)[\Lambda(N-m)-\Lambda(N+m)]$。两个相反位移 $N-m$ 与 $N+m$。
2. **模型精确抵消**：Hexagon 的枢纽恒等式（其式 (3)，本组已独立数值核对到 $1.4\times10^{-5}$，见技术报告附录 B / rig/r2）
   $$\langle T_N v_g,v_f\rangle=-B_N(b)/N .$$
   推导中 $\langle K\rangle$ 部分：$J(y)=\int[f(u)g(u+y)+g(u)f(u+y)-f(u)g(y-u)]du$，$\int J=0$（$f,g$ 双积分分割）杀掉 $w=1$ 的极点，位移后只剩 $k=1$ 项，而 $J(1)=0$（因 $g\equiv1$ 在 $[9/10,11/10]\supset\mathrm{supp}f$）⇒ $\langle K v_g,v_f\rangle=0$ **精确**；$\langle D\rangle=0$ 由 $m\ne n$ 支撑分离**精确**。
3. **算术不抵消**：剩下的 $\langle P\rangle$ 经奇特征正交性化为 $\sum_{m\equiv\pm n}$，只在 $n=N\pm m$ 处有值，于是就是 $B_N$——**一个有限算术和**，完全不含 L-零点（除了 GRH 用于移围道）。

### 1.2 抽象成频率语言（本任务的新工具）

在 $t$-方向频率 $\tau$（即测试函数展开 $h(\sigma+it)=\int\hat h(\tau)e^{i\tau t}d\tau$）下，三部分的"选择定则"【数值 + 结构推导】：

| 部分 | 频率结构 | 选择定则 | 依据 |
|---|---|---|---|
| $D$ | Toeplitz，符号 $D_N(2\sigma+iy)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-2\sigma}n^{-iy}$ | **对角**：只有落在 $\{-\log n\}$ 上的公共频率才非零（严格说这是 Toeplitz 部分；乘上 $1/(1+s)$ 后展宽约 $\Delta\sim1$、尾巴 $e^{-|\Delta|}$，见 §2 注） | 【已证】$\langle D h,h\rangle=\sum\Lambda^2(n)n^{-1}|H(n)|^2$，$H(n)\propto\hat h(-\log n)$ |
| $K$ | 因子形式，含 $(\pi/N)^{s+\bar z}P_N\zeta(1-s-\bar z)X_1(s)X_1(\bar z)$ | **近似对角**（数值：$\tau_1=-6.4$ 行对角 $0.875$，失谐 $\Delta=1.7$ 时只有 $0.008$） | 【数值】freq_map3 |
| $P$ | 低秩 $(2/\varphi)\sum_\chi a_\chi\otimes\bar a_\chi$ | **对角（$m=n$，被 $-D$ 抵消）＋非对角位移** $\Delta=\log(m/n)$，$m\equiv\pm n\ (N)$ | 【已证】技术报告 §4.2 一般公式 |

因此：**$\langle T u,v\rangle=\langle P u,v\rangle-\langle D u,v\rangle-\langle K u,v\rangle$，而失谐（$\tau_u\ne\tau_v$）会自动杀掉 $D$ 与 $K$，只留下 $P$ 的位移项。**这正是 Hexagon 恒等式 (3) 的一般形式；Hexagon 的 $v_g,v_f$ 只是"支撑几何恰好让 $K$ 精确为零"的特例。

**数值频率字典**（Hann² 窗白化基，$|\tau|\le6.5$，49 维有效；表为归一化双线性商 $\langle X u_{\tau_1},u_{\tau_2}\rangle$，见 freq_map3.py 输出）：

| $\tau_1$ | $\tau_2^*$（使 $|T|$ 最大） | $\mathrm{Re}\langle P\rangle$ | $\mathrm{Re}\langle D\rangle$ | $\mathrm{Re}\langle K\rangle$ | $\langle T\rangle$ |
|---|---|---|---|---|---|
| -6.40 | -4.70 | +0.1828 | -0.00123 | -0.00799 | **+0.1920** |
| -5.60 | -2.00 | +0.1489 | +0.0112 | +0.00326 | +0.1344 |
| -5.30 | -3.70 | -0.1043 | +0.1586 | -0.1273 | -0.1355 |
| -2.00 | -6.50 | -0.2047 | -0.0839 | +0.0449 | -0.1658 |
| -5.00 | -4.70 | +0.5603 | +0.7160 | -0.2655 | +0.1099 |

（注：第 1 行就是"模型抵消、算术留下"的干净实例；第 3/5 行显示 $P,D,K$ 各自都大而组合相消——这就是难以"逐项绝对值"估计的原因。）

---

## 2. 问题 ①：$(u,v)$ 使 $\langle Ku,v\rangle=0$ 而 $\langle Pu,v\rangle-\langle Du,v\rangle\ne0$？

### 2.1 三个层次的回答

**(a) 形式层面【已证】**：$K$ 是 Hermitian 紧算子。若 $Kv\ne0$，取 $u\perp Kv$（$\mathrm{codim}=1$ 超平面内）即得 $\langle Ku,v\rangle=(Kv)^Hu=0$ 精确；同时 $\langle(P-D)u,v\rangle$ 一般是 $v$ 的非零线性泛函，除非 $(P-D)^*v$ 恰好平行于 $Kv$。**几乎对所有 $v$ 都成立**（"坏 $v$"是闭的真子集）。所以 ① 的答案在算子层面无条件是"是"。
**但这个答案是空的**：它不提供任何可计算量，也不能解决 N→∞ 的一致性问题。

**(b) 显式/可证层面【已证（组内已核）】**：Hexagon 的 $(v_g,v_f)$ 提供 $\langle K\rangle=0$ **精确**（$J(1)=0$ 的支撑几何）且 $\langle D\rangle=0$ 精确（支撑分离），$\langle P\rangle=-B_N/N\ne0$。恒等式 (3) 被 rig/r2 核到比值 $1.0000142$（$T=640$）。**这是 ① 的"真实"答案**：不只是存在，而且有闭式。

**(c) 频率失谐层面【数值】**：一般的一对窄带测试函数即可；见 §1.2 表第 1 行，$\langle T\rangle=0.192$，其中 $K$ 只占 4%、$D$ 占 0.6%。这是"可自由调参"的版本（不必依赖 $g\equiv1$ 的刚性几何）。

**注（"对角"的精确含义与泄漏）**：$D$ 的 Toeplitz 部分在频率上严格对角（频率集 $\{-\log n\}$），但完整核含两个 $1/(1+s)$ 因子，它们的频率展宽是**单侧指数**的（$e^{-(1+\sigma)|\Delta|}$）。数值验证（debugD.py，高斯窗）：固定 $\tau_1=-2$，$\langle D u_{\tau_1},u_{\tau_2}\rangle$ 从 $\Delta=0$ 的 $4.255$ 降到 $\Delta=3.4$ 的 $0.299$（≈7%），与 $e^{-1.06\Delta}\times$（大符号 $|D_N|_{\max}=68$）一致；$K$ 的泄漏更小（$\tau_1=-6.4$ 行：对角 $0.875$，$\Delta=1.7$ 处 $0.008$，衰减约 $10^2$）。所以"频率失谐杀 $D,K$"的代价是**窄窗**；窗口越宽（$n$ 质量越大）泄漏越大——这也解释了为什么 Hexagon 必须用刚性支撑几何（$J(1)=0$）而不是靠"窄窗"来做精确抵消。

### 2.2 致命之处：这个机制的**量级天花板**【已证（在其参数框架内）】

把 Hexagon 的推理链抽象成"一个机制能输出多大"：

$$\text{输出}\ \|T_N\|\ \ge\ \frac{|B_N|}{N\,\|v_f\|\,\|v_g\|},\qquad
\|v_f\|\ \asymp\ \frac{M^{\alpha+1}}{\sqrt{NH}}\ (\text{式(2)的量级}),\quad \|v_g\|=O(1).$$

其中 $\|v_f\|$ 的量级**可以严格下界**（这是天花板论证的关键一步）：由式 (2)，
$$\|v_f\|^2=\frac1{2\pi}\int_0^\infty (Nu)^{2\alpha}\frac{|f/2-uf'|^2}{1+(Nu)^{-2(\beta-\alpha)}}du
\ \ge\ c\,M^{2\alpha}\int u^3\Big|\Big(\frac{f}{\sqrt u}\Big)'\Big|^2du
\ \ge\ c'\,M^{2\alpha}\Big(\frac MN\Big)^3\Big(\frac NH\Big)^2\cdot\frac HM
=\ c'\,M^{2\alpha}\frac{M^2}{NH},$$
（第一步用 $f/2-uf'=-u^{3/2}(f/\sqrt u)'$、$(Nu)^{2\alpha}\asymp M^{2\alpha}$；第二步是宽度 $H/N$ 区间上的 Poincaré 不等式 $\int|g'|^2\ge(\pi N/H)^2\int|g|^2$；第三步 $\int|g|^2=\int f^2/u\,du\asymp H/M$）⇒ $\|v_f\|\gtrsim M^{\alpha+1}/\sqrt{NH}$（$M^{\alpha}=e^{\alpha\log M}\le e$ 是 O(1)）。同理 $\|v_g\|\ge c>0$（$g$ 的过渡带贡献）。

- 分子上界（平凡）：$|B_N|\le\sum\Lambda(m)b(m)(\Lambda(N-m)+\Lambda(N+m))\lesssim H\log^2N$；**实际能证的只有 Maier/Buchstab 给的 $|B_N|\gg H$，且必须 $H=z^u,\ M=zH$（$z=(\log N)^d$）**。
- 于是 $\|T_N\|\gtrsim\dfrac{H^{3/2}}{M\sqrt N}=\dfrac{H}{M}\sqrt{\dfrac HN}=\dfrac1z\sqrt{\dfrac HN}$。
- 支撑约束：$b$ 支撑在 $(0,N/10)$，$[M,2M]\subset(0,N/10)\Rightarrow M<N/20\Rightarrow H<M<N/20$，故 $\sqrt{H/N}<1/\sqrt{20}$。

> **推论【已证·条件于“只允许 Maier 型 $B_N\gg H$ 的构造”】**：$\|T_N\|\lesssim \dfrac{1}{z\sqrt{20}}=\dfrac{1}{\sqrt{20}(\log N)^d}\to 0$。
> 而 (S) 要的是 $\|T_N\|\ge c_0>0$。**差一个因子 $z=(\log N)^d$，且这个因子就是 Maier 结构的"粗糙数密度"损失，无法去掉。**

**如果硬要突破这个天花板**，唯一可能是让 $|B_N|$ 达到 $\Theta(H\log N)$ 或至少 $\Theta(H)$ **在 $M\sim N/20$（即 $H\sim M$，没有 Maier 结构）时**。这时 $B_N$ 是两个长度 $\sim H$ 的位移素数和之差：
$$\sum_m\Lambda(m)b(m)\Lambda(N-m)-\sum_m\Lambda(m)b(m)\Lambda(N+m).$$
两段各自 $\sim H$（PNT 给每个 $\Lambda$ 平均 1），**差是 PNT 级误差 $o(H)$**；要它 $\gtrsim H$ 需要"两个位移窗口的素数计数相差常数倍"在无穷多 N 上成立。这正是**奇偶障碍（parity problem）**禁止的：$\Lambda$ 的双线性相关在常数相对精度上不可由 sieve 触及（线性筛的"素数检测"精度只到 $o(1)$ 相对误差）。所以【推测，但把握很高】：**这个机制不能给出 (S) 的 c_0**。

**另一个独立证据（数值）**：在 L² 归一化的高斯窗族里扫描所有 $\tau_1-\tau_2\ge0.5$ 的对（$w=1,1.5,2,3$，步长 0.1），最大 $|\langle Tu,v\rangle|/(\|u\|\|v\|)=0.46$，且最优处 $\langle D\rangle,\langle K\rangle$ 都**没有**抵消（$D=2.5,K=-0.81$）；要求 $|\langle D\rangle|<0.01$ 且 $|\langle K\rangle|<0.01$ 的对**一个也没有**（bilinear_scan.py / final_exp.py）。也就是说：能"抵消模型"的那些对，输出都远低于 $\|T\|=3.47$ 的 10%——与 2.2 的量级分析一致。

---

## 3. 问题 ②：带限坍缩 + 位移差，能造出新测试函数吗？

### 3.1 答案：不能，且原因是结构性的

**两个事实**：

1. **【已证·GRH(N) 下】带限坍缩**（技术报告 §4.1）：若 $h$ 的 $t$-频谱支撑于 $|\xi|\le\Xi$ 且 $e^\Xi<N/2$，则 $\langle P_Nh,h\rangle=\langle D_Nh,h\rangle$，从而 $\langle T_Nh,h\rangle=-\langle K_Nh,h\rangle$。
2. **【数值】$K$ 在带限子空间上几乎为零**：

| 方法 | 基 | 坍缩误差 $\|P-D\|/\|D\|$ | $\max|\mathrm{eig}(K_{\rm bl})|$ | $\max|\mathrm{eig}(T_{\rm bl})|$ |
|---|---|---|---|
| 7 维严格带限（$\psi$ 紧支，半宽 0.6，$\Xi=4.2$） | 白化 | $3.2\times10^{-4}$ | $1.5\times10^{-3}$ | $7.1\times10^{-5}$ |
| 27 维严格带限（半宽 0.3） | 白化 | $1.7\times10^{-2}$（离散化污染） | $1.0\times10^{-1}$ | $4.8\times10^{-2}$ |
| 正交 DFT 带限，$\Xi=2.0$（维 26） | 酉 | $9.1\times10^{-3}$ | $[-5.7\times10^{-3},2.1\times10^{-3}]$ | $1.3\times10^{-2}$ |
| 正交 DFT 带限，$\Xi=3.0$（维 38） | 酉 | $7.7\times10^{-3}$ | $[-1.6\times10^{-2},2.0\times10^{-2}]$ | $1.9\times10^{-2}$ |
| 正交 DFT 带限，$\Xi=4.4$（维 58） | 酉 | $2.2\times10^{-2}$ | $[-1.7\times10^{-1},1.5\times10^{-1}]$ | $4.8\times10^{-2}$ |

（代码 `bandlimited.py`、`dft_band2.py`；后者输出 `bandlimit_dft.json`。$\Xi\le4.4<\log 97=4.575$，满足 $e^\Xi<N/2=97$。）

**结论【数值】**：带限子空间上 $\max|\langle Th,h\rangle|/\|h\|^2$ 只有 $10^{-2}$ 量级（且随 $\Xi\to\log(N/2)$ 缓慢增长），**距离任何 $c_0$ 两个数量级**。而带限子空间之外（$|\xi|\gtrsim\log(N/2)$）才是 $\|T\|=3.47$ 的所在（rig/s3：顶特征向量 91% 能量在 $|\xi|>\log97$）。

### 3.2 为什么"带限 + 位移"必然互斥（概念）

- 位移差 $m\equiv\pm n\bmod N$ 的非零项需要 $\max(m,n)\ge N$（§4.2 一般公式）。带限条件 $e^\Xi<N/2$ 恰好保证 $n\le e^\Xi<N/2$，于是 $m\equiv\pm n$ 只能落在 $m=n$（被 $-D$ 抵消）——**位移差项就是坍缩定理里被丢掉的那一项**。
- 反过来，要让位移差可见，必须让测试函数在 $|\xi|\gtrsim\log(N/2)$ 有 $\Omega(1)$ 的频谱质量。这时 $H(n)$ 的 $n$-支撑到达 $\gtrsim N/2$，而 Hardy 权重 $(Nu)^{2\alpha}$ 与 $|f/2-uf'|$ 的代价（式 (2)）开始付 $\sqrt{N/H}$ 的范数账——这正是 §2.2 的 $H^{3/2}/(M\sqrt N)$ 天花板的来源。
- 一句话：**$T_N$ 被设计成"光滑部分恒等于 0"的算子；$\|T_N\|$ 就是"频带边缘的非光滑算术"，而 Hexagon 机制的算术部分同样是频带边缘的；二者都活在边缘，但一个求范数（需要 $c_0$），一个求矩阵元（只需 polylog）。这就是 (S) 与 (R) 的真实分水岭。**

---

## 4. 可执行的下一步（3 条，按推荐度）

### 下一步 1【推荐·用于 (R)，给 task-30 收尾】把"机制天花板"写成可引用的定量命题，别再做 (S) 的尝试
- **算什么**：
  1. 把 §2.2 的推导写成严格命题（"Hexagon 型构造的输出 $\le 1/(z\sqrt{20})=1/(\sqrt{20}(\log N)^d)$"），核对每一步用的是他们自己的 Lemma 2.1 与 norm formula (2)；
  2. 数值上验证 $|B_N(b)|/H$ 在 $N=194,262,382$ 上随 $H$（$H=z^u$，$z$ 取小值）的实际值：预期 $\lesssim\log\log N$ 而不是常数——若如此，"$B_N\gg H$" 在他们的可行参数区内并未数值显现（只有渐近 Maier 构造才声称有）。
- **预期**：得到"Hexagon 线只能证 (R)"的干净结论。
- **成功判据**：命题的每个常数都能从 Hexagon 原文 + 我们的 norm formula (2) 直接读出；数值表至少 3 个 N。
- **注意**：这正是 task-30 需要的"外部定理核对"的简化版；不要再花机时做 $T>640$ 的矩阵元。

### 下一步 2【可选·用于 (S) 的“反向利用”】把 $K$ 的带缘符号（band-edge symbol）算出来，看能否**解析**证明 $\|T\|\ge c_0$
- **算什么**：在 $t$-频率表示下算 $K$ 的对角符号 $\kappa(\tau)\approx\langle K u_\tau,u_\tau\rangle/\|u_\tau\|^2$ 作为 $\tau$ 的函数（$u_\tau$ = 窄带窗），验证它是否在 $\tau\lesssim-\log(N/2)$ 处快速增长（本报告粗测：$|\kappa|$ 从 $\tau=-4.1$ 的 $0.065$ 升到 $\tau=-6.5$ 的 $3.9$）；若 $\kappa(\tau)$ 有显式闭式（$K$ 核全是 $\zeta$、Euler 乘积、$\Gamma$ 比值，**无 L-零点**），就可能对 $\langle T h,h\rangle$ 给出**解析**下界。
- **预期**：$\kappa(\tau)$ 在带缘 $\tau\approx-\log N$ 处 $\sim c>0$，且可由 $\zeta(1-2\sigma)$ 的负性与 $X_1$ 的渐近给出。**但**注意 rig/s3 已给出反证性证据：$\langle T\rangle$ 的正性主要来自 $\langle K\rangle<0$ 的大负值，而 $K$ 的二次型在带限区被压制；要在带缘工作就必须付范数代价（§2.2）。所以这条更可能是"给出 $\|T\|\ge c_0$ 的**新等价形式**"而非直接证明。
- **成功判据**：得到 $\langle T h,h\rangle\ge c_0\|h\|^2$ 对某个**显式** $h$（带缘窗，$\|h\|_{H^2}$ 归一）的严格下界——哪怕 $c_0=10^{-3}$，也是 (S) 的严格否定（因为 (S) 是 $o(1)$）。
- **失败判据**：若算出的最优显式 $h$ 的商 $\to0$（随 $\Xi\to\log(N/2)$ 反而下降），则**判定**："显式带缘函数"路线封死，必须回到 48 维集体对齐。

### 下一步 3【最有理论价值·把否定变成定理】证明"频率失谐机制的普适天花板"
- **算什么/证什么**：设 $u,v$ 的 $\tau$-支撑间距 $\ge\delta>0$。则 $\langle Du,v\rangle=\langle Ku,v\rangle=0$（或 $\le e^{-c\delta\log N}$），于是 $\langle Tu,v\rangle=\langle Pu,v\rangle$，而 $\langle Pu,v\rangle$ 只来自位移对 $(m,n)=(n\pm N)$：证明
  $$|\langle Tu,v\rangle|\ \lesssim\ \frac{\|u\|\|v\|}{\sqrt N}\cdot\mathrm{polylog}(N)\cdot(\text{位移对的算术密度因子}),$$
  从而**任何**此类构造的 $\|T\|$ 下界都是 $o(1)$。若成立，就是一条真正的"不可能性定理"，把 (S) 的所有"模型抵消"类尝试一次性排除。
- **预期**：$\delta$-分离给出指数小（$e^{-c\delta\log N}$ 或 $(N)^{-c\delta}$）的 $D,K$ 泄漏；位移和受 $\sum_{m\equiv\pm n}\Lambda\Lambda/\sqrt{mn}$ 与 $\|u\|\|v\|$ 的比值控制，正是 $1/\sqrt N$ 型。
- **成功判据**：写出带显式常数的引理链（可用 $H(n)$ 的 Fourier 支撑 + 特征正交性，不需要 GRH 以外的输入），并数值验证 $N=194$ 的 $\delta$-分离对的上界成立（本报告 §2.1 表即为雏形）。
- **这是本任务最值得投入的一条**：它不依赖 (S)/(R) 的数值争议，且直接回答"Hexagon 思想能不能打 (S)"这个一般性问题。

---

## 5. 诚实边界

1. 所有数值在 $N=194$、$\alpha=0.06$、$\beta=1/8$、$T=10$、$dt=0.03$ 的**离散算子**上（读 rig/s3/op.npz，即 audit/a 的论文口径）。$T=10$ 相对 $T=20$ 使范数偏低约 4%（audit/a），故本报告的"小量"结论方向安全（不会把大误判成小），但绝对值不可当定理。
2. 带限子空间的 $\max|\mathrm{eig}|$ 依赖基底与离散化：正交 DFT 基（酉）给出的 $1.3\times10^{-2}\to4.8\times10^{-2}$ 里含离散化污染（$\|P-D\|/\|D\|$ 有 1–2% 的相对误差，故 $T_{\rm bl}$ 的 $O(10^{-2})$ 中有一部分不是物理的）。7 维严格带限基的 $7.1\times10^{-5}$ 更干净但维数低。**结论"带限区给不出 c_0"在两种基下都成立**，但精确上界未定。
3. §2.2 的"天花板"是**条件性**的：它以"只允许 Maier 型 $B_N\gg H$ 构造"为前提。把它升级为无条件不可能性定理就是下一步 3，**尚未完成**。
4. "奇偶障碍禁止 $|B_N|\gtrsim H$"是【推测】（基于 sieve 的 parity 现象，不是该具体命题的已知定理）。
5. Hexagon 原文的 $\|v_f\|\ll M/\sqrt{NH}$、$\|v_g\|\ll1$、$B_N\gg H$ 三个估计中，我们只独立核对了恒等式 (3)与 $J(1)=0$；$B_N\gg H$（Maier 部分）**未核**（task-30 在做）。若 Maier 部分不成立，则 Hexagon 对 (R) 的反驳也不成立——但这不影响本报告关于"机制天花板"的结论（天花板只用了他们的参数关系与 norm formula）。
6. 本报告**没有**给出任何 (S) 的严格否定或肯定；也没有发现在 Hexagon 思想内升级到 (S) 的路径。**明确：找不到。**

---

## 6. 复现

```bash
cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
./.venv/bin/python r/hex/b/freq_map2.py    # 频率字典（Hann 窗）       ~10 s
./.venv/bin/python r/hex/b/freq_map3.py    # 带宽限压缩 + 分解表        ~15 s
./.venv/bin/python r/hex/b/bandlimited.py  # 严格带限基（紧支 psi）     ~10 s
./.venv/bin/python r/hex/b/dft_band2.py    # 正交 DFT 带限压缩表        ~15 s
./.venv/bin/python r/hex/b/bilinear_scan.py# 双线性对扫描               ~60 s
```

关键读数（复核用）：
- 模型抵消对：$\tau_1=-6.40,\tau_2=-4.70$ ⇒ $\langle P\rangle=+0.183,\langle D\rangle=-0.0012,\langle K\rangle=-0.0080,\langle T\rangle=+0.192$。
- 带限坍缩：严格带限 7 维基 $\|P-D\|/\|D\|=3.2\times10^{-4}$，$\max|\mathrm{eig}(T_{\rm bl})|=7.1\times10^{-5}$。
- 正交 DFT 带限：$\Xi=2.0$ 维 26，$\max|\mathrm{eig}(T_{\rm bl})|=1.31\times10^{-2}$；$\Xi=4.4$ 维 58，$4.83\times10^{-2}$。
- $\|T\|_{\rm op}=3.4731$（rig/s3, $T=10$），用于对照"机制只抓到 ≤10%"。
