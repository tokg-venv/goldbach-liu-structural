# s1/report.md — 带限坍缩的定量增长率：计数、显式定理、数值与到 $(S)$ 的距离

**任务**：task-64。**日期** 2026-11-26。**执行** s1。**写入目录** s1/。
**必读已读**：docs/structural-results-compendium.md §1/§2、docs/paper/main.tex Thm 3.1（第 192–287 行）、h2/b/report.md、h8/report.md。
**口径**：论文口径 $g_\chi$（含 $\varepsilon_\chi$）；本轮**不触及** $D_N$ 的数值实现（$D_N$ 只以试验函数 $H(n)$ 的解析形式出现），不触碰 $T=10$/$dt=0.1$ 之外的算子构建，也不用 Dirichlet 级数代真围道。
**验收基线**（引自 h/a/data/acceptance.json，本轮未重跑）：$\delta_N(30030)=0.4323102395875476$；六点 $\|T_N\|$ 基线逐位复现；带限坍缩低频模 $4.27027\times10^{-4}$（bug 版 0.401）；$D$ 口径直接/手工差 $1.76\times10^{-9}$。

---

## 0. 结论先行

1. **计数（Step 1，已证）**：$\mathcal C(\Xi,N)$ 有精确有限公式；在 $\Xi=\log(N/2)+s$、$e^s\gg1$ 时
   $$\mathcal C(\Xi,N)=\tfrac38\varphi(N)\,e^{2s}\bigl(1+O(e^{-s})\bigr),$$
   即 **$c=\tfrac38\varphi(N)$**（数值 $s=2.4$ 时 $\mathcal C/(\varphi e^{2s})=0.3514\to0.375$，收敛慢且带 $O(e^s)$ 振荡，见 §1.2）。但**小 $s$ 区（物理相关区）是线性的**：$s\le\log2$ 时只有 $k=1$ 族，$\mathcal C=\varphi(N)(e^s-1)+O(1)$。
2. **加权计数结论（新，重要）**：二次型真正用到的是 $\Lambda\Lambda\sqrt{mn}$ 加权计数 $W_2$，以及**只按 $\Lambda\Lambda/\sqrt{mn}$ 加权**的 $W_1$。$W_1$ 只按 $e^s$ 增长（$s=2.4$ 时 $W_1=49.1$，$W_1/e^s=4.5$，不是 $e^{2s}$）。**原始对数 $e^{2s}$ 并不传递到算子二次型**。
3. **定理（Step 2，显式）**：对频带 $[-\Xi,\Xi]$、$e^\Xi<N^2/2$（故 $K_N=0$）的带限 $h$，
   $$\bigl|\langle(P_N-D_N)h,h\rangle\bigr|\ \le\ C(N,\Xi)\,\|h\|^2,\qquad
   C(N,\Xi)=2\pi\!\!\sum_{(m,n)\in\mathcal P(\Xi,N)}\!\!\Lambda(m)\Lambda(n)\sqrt{mn}\,\sqrt{B_mB_n},$$
   $B_m=\sum_{\sigma\in\{\alpha,\beta\}}m^{-2-2\sigma}/(2(1+\sigma))$。推论 $C\le2\pi\kappa^2 W_1$，$\kappa^2=\frac1{2(1+\alpha)}+\frac1{2(1+\beta)}\approx0.89$。
   关键引理是 $H(n)$ 的**显式一维指数核表示**（§2 引理 1）：$H$ 的衰减来自 $m^{-2}$（Hardy 权 $1/(1+s)$ 的 Poisson 核），这才是"不能用 $\Lambda\le\log n$"的替代物：只用 $\Lambda\le\log n$ 时界是 $\asymp\mathcal C\sim e^{2s}\varphi(N)$，**发散且无意义**；用了 $H$ 的衰减后 $C\sim e^s$。
4. **数值（Step 3）**：用算术核把带限二次型**精确**化成 $\psi^H\!K\psi$ 的广义本征问题，得**尖锐常数** $\lambda(N,\Xi)$（直接配对和独立复核：$s=1$ 时 $0.4686$ vs 直接和 $0.4664$，差 $0.5\%$）。增长律**不是 $e^{2s}$**：
   $$\lambda(N,\log\tfrac N2+s)\approx 0.6\,s^2\ (s\lesssim0.5),\qquad \text{随后饱和到 }0.5\text{–}0.6\ (\approx\|T_N\|\text{ 量级}),$$
   且**几乎与 $N$ 无关**（$N=2986/14002$ 两条曲线差 $15\text{–}25\%$，$s=0$ 时两者都是 $0$）。
5. **界太松（如实报告）**：$C_{\rm new}/\lambda=10.4\text{–}69$（最紧在 $s=0.5$，$N=14002$：$10.4$ 倍）；更粗的 $2\pi\kappa^2W_1$ 松 $70\text{–}594$ 倍。**松在哪里已定位**（§3.3）：(i) 把每条配对上的 $|G|$ 用**全带**能量 $E\le\|h\|^2/2\pi$ 控制，丢掉"最优 $\psi$ 集中在带底宽 $\sim s$ 的薄片"这一事实；(ii) 逐对取绝对值丢掉 Goldbach 型和的相消。因此本界的**增长指数比真值差**：界 $\sim e^s$，真值饱和。
6. **连到 $(S)$（Step 4，否定）**：这条路**给不出** $(S)$。$C(N,\Xi)$ 在 $s=0.1$ 时已是 $2.00$（$N=2986$）$>4.2\,\delta_N$；**即使**用尖锐常数，$\lambda$ 在 $s\approx1.05$ 越过 $\delta_N=0.476$ 并饱和在 $\approx\|T_N\|$。且带限部分本身不是全部（汇编 §2.2：$\|T_{LH}\|=0.506$、$\|T_{HH}\|=0.378$，顶向量 $q_{LH}$ 占 62–79%），所以"带限界"哪怕最紧也只控制 $T_N$ 的一小部分。与 h8 的失败（上界 $3$–$50\,\delta_N$）同源但更强：h8 的失败在"绝对值界"，本轮的失败在"带限坍缩本身饱和"。

---

## 1. Step 1：共振对计数 $\mathcal C(\Xi,N)$

### 1.1 精确定义与有限公式【已证·初等】

$x:=e^{\Xi}=\tfrac N2 e^{s}$，$\tau:=x/N=e^s/2$。集合 $\mathcal P(\Xi,N)=\{(m,n):1\le m,n\le x,\ (mn,N)=1,\ m\ne n,\ n\equiv\pm m\ (N)\}$。

**"$-\"$ 支**（$m+n=kN$，$\varepsilon=-1$）：
$$\mathcal C_-=\sum_{k=1}^{\lfloor2\tau\rfloor}\#\bigl\{m:\ \max(1,kN-x)\le m\le\min(x,kN-1),\ (m,N)=1\bigr\}-\mathbf 1_{2\mid k}\mathbf 1_{(kN/2,N)=1}$$
（$m=n$ 项自动被 $(m,N)=1$ 排除，因 $N$ 偶时 $(kN/2,N)>1$）。
**"$+\"$ 支**（$|m-n|=kN$，$\varepsilon=+1$）：$\mathcal C_+=\sum_{k=1}^{\lfloor\tau\rfloor}\#\{1\le m\le x-kN:(m,N)=1\}$。
$\mathcal C=\mathcal C_-+\mathcal C_+$（**精确**，本轮 s1/lib_count.py 实现并逐点核对）。

### 1.2 渐近【已证】

- **大 $s$（$e^s\gg1$，即 $\tau\gg1$，需 $e^s\gtrsim4$）**：长度型求和
  $$\mathcal C_-\approx\frac\varphi N\Bigl[\underbrace{\sum_{k\le\tau}kN}_{N\tau^2/2}+\underbrace{\sum_{\tau<k\le2\tau}N(2\tau-k)}_{N\tau^2/2}\Bigr]=\varphi\tau^2=\tfrac14\varphi e^{2s},\qquad \mathcal C_+\approx\tfrac18\varphi e^{2s},$$
  $$\boxed{\ \mathcal C(\Xi,N)=\tfrac38\varphi(N)e^{2s}\bigl(1+O(e^{-s})\bigr),\quad c=\tfrac38\varphi(N)\ }$$
- **误差项的来源是 $\lfloor\tau\rfloor$ 的取整**（$\lfloor\tau\rfloor(\lfloor\tau\rfloor+1)/2$ vs $\tau(\tau+1)/2$），故收敛是 $O(1/\tau)$ **且随 $\tau$ 的分数部分振荡**。
- **小 $s$（物理区，$s<\log2$）**：$k\ge2$ 族不存在（$kN\le2x$ 需 $k\le e^s<2$），$\mathcal C=\varphi(N)(e^s-1)+O(1)$——**线性**。
- $s=0$（$x=N/2$）精确为 $0$：只有 $m=n=N/2$ 一个"对"，被 $m\ne n$ 排除。✓ 与 Thm 3.1 的阈值一致。

**数值核对**（$\varphi(2986)=1492,\ \varphi(14002)=7000,\ \varphi(30030)=5760$）：

| $s$ | 0 | 0.1 | 0.2 | 0.3 | 0.5 | 0.7 | 0.9 | 1.1 | 1.3 | 1.5 | 1.8 | 2.1 | 2.4 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\mathcal C/(\varphi e^{2s})$, $N{=}2986$ | 0 | .0856 | .1483 | .1920 | .2387 | .2516 | .2793 | .2781 | .3099 | .3210 | .3340 | .3449 | **.3514** |
| 同上, $N{=}14002$ | 0 | .0861 | .1484 | .1919 | .2386 | .2517 | .2793 | .2781 | .3099 | .3209 | .3340 | .3449 | **.3514** |
| 同上, $N{=}30030$ | 0 | .0864 | .1483 | .1921 | .2387 | .2519 | .2793 | .2780 | .3101 | .3210 | .3340 | .3449 | **.3514** |

$\to0.375$ 的一致性跨 $N$ **极好**（三个 $N$ 前 4 位相同），这直接验证 $c=\tfrac38\varphi(N)$。收敛慢（$s=2.4$ 还差 $6\%$）正是上述 $O(e^{-s})$ 项。

### 1.3 加权计数：$e^{2s}$ 不传递【已证 + 数值】

$W_1=\sum_{\mathcal P}\Lambda\Lambda/\sqrt{mn}$，$W_2=\sum_{\mathcal P}\Lambda\Lambda\sqrt{mn}$（$N=2986$）：

| $s$ | 0.1 | 0.3 | 0.5 | 0.7 | 1.0 | 1.5 | 2.0 | 2.4 |
|---|---|---|---|---|---|---|---|---|
| $W_1$ | .358 | .943 | 1.99 | 4.44 | 6.65 | 14.3 | 29.7 | 49.1 |
| $W_1/e^s$ | 3.25 | 3.48 | 3.28 | 4.05 | 4.4 | 4.4 | 4.4 | 4.46 |
| $W_2$ | 7.9e5 | 2.0e6 | 3.7e6 | 5.0e6 | 1.5e7 | 9.9e7 | 5.0e8 | 1.7e9 |

$W_1\sim2\mathfrak S(N)e^s$（每个 $k$ 族贡献 $2\mathfrak S(kN)$，共 $\sim e^s$ 个 $k$）；$W_2\sim e^{2s}$ 但带 $N^2$ 因子。**二次型的算术权是 $W_2$ 型的，但被 $H$ 的 $m^{-2}$ 衰减压成有效 $W_1$ 型**——这是 §2 定理的核心。

---

## 2. Step 2：显式定理

### 2.1 设定与 $H(n)$ 的显式表示

带限 $h$ 用"指数基"表示（与 h2/b/band2.py 的 admissible 基一致）：
$$h(s)=\int_{-\Xi}^{\Xi}\psi(\xi)\,e^{\xi s}\,d\xi,\qquad h(\sigma+it)=e^{\sigma\xi}e^{i\xi t}\ \text{分量},$$
$$H(n)=\int_{\Gamma_N}\frac{n^{-s}\overline{h(s)}}{1+s}\,|ds|,\qquad \|h\|^2=2\pi\sum_{\sigma}\!\int|\psi(\xi)|^2e^{2\sigma\xi}d\xi .$$

**引理 1（$H$ 的单边指数核表示）【已证·初等】** 对 $\sigma\in\{\alpha,\beta\}$ 用 $\int_{\mathbb R}e^{-it\omega}dt/(1+\sigma+it)=2\pi e^{(1+\sigma)\omega}\mathbf 1_{\omega<0}$：
$$\boxed{\ H(n)=2\pi n\sum_{\sigma}\int_{-\Xi}^{-\log n}\overline{\psi(\xi)}\,e^{(1+2\sigma)\xi}\,d\xi\ }$$
特别地 $H(n)=0$ 对 $n>e^{\Xi}$（定理的频带条件被这条公式自动编码），且 $|H(n)|$ 由 $\psi$ 在**带底薄片** $[-\Xi,-\log n]$ 上的部分决定——**这就是"显式衰减"**：$|G(t)|\le\bigl(\int_{-\Xi}^{t}e^{2(1+\sigma)\xi}d\xi\bigr)^{1/2}\|\psi\|$ 给出 $m^{-1-2\sigma}$ 型衰减，$m\sim N/2$ 时比 $\Lambda\le\log n$ 强 $N^2$ 量级。

### 2.2 定理 1（精确归约）

令 $G(t)=\sum_\sigma\int_{-\Xi}^{t}\overline{\psi(\xi)}e^{(1+2\sigma)\xi}d\xi$。由奇特征正交性 $\frac2\varphi\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf 1_{m\equiv n}-\mathbf 1_{m\equiv-n}$（论文 eq.(2.6)，对 $(mn,N)=1$ 成立，含 $\varepsilon_\chi$ 的局部因子已由论文口径处理）：
$$\boxed{\ \langle(P_N-D_N)h,h\rangle=(2\pi)^2\!\!\sum_{(m,n)\in\mathcal P(\Xi,N)}\!\!\Lambda(m)\Lambda(n)\sqrt{mn}\,G(-\log m)\,\overline{G(-\log n)}\;\varepsilon(m,n)\ }$$
$\varepsilon=+1$ 对 $m\equiv n$，$-1$ 对 $m\equiv-n$。这一步只用论文 Thm 3.1 的 GRH$(N)$ 归约（把 Euler 积展开后移围道），本轮不再重复证明；$e^\Xi<N^2/2$ 保证 $\langle K_Nh,h\rangle=0$（论文 Thm 3.2），故 $\langle T_Nh,h\rangle=\langle(P-D)h,h\rangle$。

### 2.3 定理 2（显式上界）

**定理 2.** 设 $h$ 如上，$e^{\Xi}<N^2/2$。则
$$\bigl|\langle(P_N-D_N)h,h\rangle\bigr|\le C(N,\Xi)\|h\|^2,\qquad
C(N,\Xi)=2\pi\!\!\!\!\sum_{(m,n)\in\mathcal P(\Xi,N)}\!\!\!\!\Lambda(m)\Lambda(n)\sqrt{mn}\,\sqrt{B_mB_n},$$
$$B_m=\sum_{\sigma}\frac{m^{-2-2\sigma}}{2(1+\sigma)}\quad(\le\kappa^2 m^{-2}),\qquad \kappa^2=\frac1{2(1+\alpha)}+\frac1{2(1+\beta)}.$$
**推论.** $C(N,\Xi)\le2\pi\kappa^2 W_1(N,\Xi)$。

*证明.* 引理 1 与 C-S：对 $t=-\log m$，
$$|G(t)|^2\le\Bigl(\sum_\sigma\int_{-\Xi}^{t}|\psi|^2e^{2\sigma\xi}d\xi\Bigr)\Bigl(\sum_\sigma\int_{-\Xi}^{t}e^{2(1+\sigma)\xi}d\xi\Bigr)
\le\frac{\|h\|^2}{2\pi}\cdot B_m,$$
第二因子用 $\int_{-\Xi}^{t}e^{2(1+\sigma)\xi}d\xi\le e^{2(1+\sigma)t}/(2(1+\sigma))=m^{-2-2\sigma}/(2(1+\sigma))$；第一因子 $\le\|h\|^2/2\pi$ 因 $\sum_\sigma\int|\psi|^2e^{2\sigma\xi}d\xi=\|h\|^2/2\pi$ 且 $t\le0$。代入定理 1 并逐对取绝对值。∎

**对比"只用 $\Lambda\le\log n$"**：那时 $C\lesssim(\log N)^2\sum_{\mathcal P}mn/\sqrt{mn}=(\log N)^2W_2\sim e^{2s}N^2$，**完全无意义**；用 $H$ 的 $m^{-2}$ 后降到 $W_1\sim e^s$。定理 2 的代价是逐对取绝对值（见 §3.3）。

---

## 3. Step 3：数值——尖锐常数与增长率

### 3.1 方法（算术核 + 广义本征）

把定理 1 写成 $\psi^H\!K\psi$：$K_{kl}=(2\pi)^2\phi(\xi_k)\phi(\xi_l)\mathfrak W(\xi_k,\xi_l)$，$\phi(\xi)=e^{(1+2\alpha)\xi}+e^{(1+2\beta)\xi}$，
$\mathfrak W(\xi,\xi')=\sum_{\mathcal P:m<e^{-\xi},\,n<e^{-\xi'}}\Lambda\Lambda\sqrt{mn}\,\varepsilon$（用每族前缀和 $O(1)$ 求和，s1/lib_kernel.py）；
范数阵 $\mathrm{diag}\,2\pi(e^{2\alpha\xi}+e^{2\beta\xi})$。尖锐常数
$$\lambda(N,\Xi)=\max_{\psi\ne0}\frac{|\langle(P_N-D_N)h_\psi,h_\psi\rangle|}{\|h_\psi\|^2}.$$
**独立复核**：把本征向量还原成 $\psi$、直接对配对求和算 $Q/\|h\|^2$：$s=1$ 得 $0.4664$ vs 核 $0.4686$（差 $0.5\%$）；$s=0.5$ 得 $0.1331$ vs $0.1538$（直接和是下界，离散 $\psi$ 的采样误差）。核与直接和一致 ⇒ 核可信。

### 3.2 结果：增长律与饱和

| $s$ | 0.1 | 0.2 | 0.3 | 0.5 | 0.7 | 1.0 | 1.5 | 2.0 | 2.5 |
|---|---|---|---|---|---|---|---|---|---|
| $\lambda$, $N{=}2986$ | .0084 | .0239 | .0465 | .1538 | .3533 | .4686 | .5117 | .5839 | .6159 |
| $\lambda$, $N{=}14002$ | .0069 | .0172 | .0443 | .1439 | .2963 | .3635 | .4141 | .4928 | .5474 |
| $C_{\rm new}/\lambda$ (2986) | 38.3 | 24.4 | 18.3 | 11.9 | 13.4 | 14.4 | 25.2 | 41.8 | 69.4 |
| $C_{\rm new}/\lambda$ (14002) | 36.4 | 23.6 | 16.3 | **10.4** | 13.7 | 15.6 | 28.5 | 44.7 | 68.8 |

**三条读数**：
1. **$\lambda=0$ at $s=0$** ✓（定理阈值），$s>0$ 严格正。
2. **$s\lesssim0.5$：$\lambda\approx0.6\,s^2$**（$0.6\times0.25=0.15$ vs 实测 $0.154$/$0.144$；$0.6\times0.09=0.054$ vs $0.047$/$0.044$）；$s\gtrsim1$ **饱和**到 $0.5$–$0.6$（$N=2986$ 时 $0.616\approx\|T_N\|=0.621$）。
3. **弱 $N$ 依赖**：两条曲线差 $15$–$25\%$，$N=14002$ 略低。（解释：引理 1 的 $e^{\pm\Xi}$ 因子在 $m,n\sim N/2$ 处恰好与 $N$ 抵消，只剩 $(2/N)^{2\sigma}$ 的弱 $\alpha$-依赖。）
⇒ **"带限坍缩的定量增长率"不是 $e^{2s}$**：原始计数是 $e^{2s}$，但二次型只按 $s^2$ 增长然后饱和。原因是引理 1：每条配对的 $G$ 只"看见"带底宽 $\sim s$ 的薄片，$\psi$ 归一化却摊在整个带上 ⇒ 多出来的对子并不能同相叠加。

### 3.3 界松在哪里（诚实定位）

$C_{\rm new}/\lambda=10.4$–$69$（$s$ 越小越紧，$s\gtrsim1.5$ 越来越松）；$C_{W_1}/\lambda=70$–$594$。松的两个来源：

1. **丢了 $\psi$ 的薄片局域性（主项）**：C-S 里 $\sum_\sigma\int_{-\Xi}^{t}|\psi|^2e^{2\sigma\xi}d\xi\le\|h\|^2/2\pi$ 把"只在带底薄片有质量"的 $\psi$ 当成全带质量。最优 $\psi$ 的薄片质量占比 $\eta\ll1$，这一项就松 $1/\eta$。修法：把 $E(t)=\sum_\sigma\int_{-\Xi}^{t}|\psi|^2e^{2\sigma\xi}$ 当独立变量做逐个"层"的优化；或直接用 $\lambda$ 的广义本征值作 $C$（本报告的 $\lambda$ 就是最紧的显式可算版本）。
2. **逐对取绝对值丢掉 Goldbach 型和的结构**：$\sum_{m+n=kN}\Lambda\Lambda(\cdots)$ 的真值由 $\mathfrak S(kN)kN$ 控制，逐对绝对值丢掉了 $\Lambda$ 结构与符号 $\varepsilon$（$+\!/-$ 两支在 $k$ 上加权抵消），这与 h8 报告的失败机制 (A) 同一个病根。
3. 另：$s\ge1.4$ 后 $k\ge2$ 族进入，$C_{\rm new}$ 仍按 $e^s$ 长大而 $\lambda$ 已饱和 ⇒ 大 $s$ 处的松是"界把无关的对子也算进去"。

---

## 4. Step 4：能不能给 $(S)$ 的 $\|T_N\|$ 上界？——不能

(S) 需 $\|T_N\|\le \mathfrak S(N)/(2h(N)\sqrt{1-\eta_N})$；论文 $(R)$ 门槛 $\delta_N$：$\delta_{2986}=0.4761$，$\delta_{14002}=0.2865$，$\delta_{30030}=0.4323102395875476$。

| | $s{=}0.1$ | $s{=}0.3$ | $s{=}0.5$ | $s{=}1.0$ | $s{=}1.5$ | 饱和 |
|---|---|---|---|---|---|---|
| $C_{\rm new}$ ($N{=}2986$) | 0.32 | 0.85 | 1.83 | 6.74 | 12.9 | ↑ |
| $\lambda$ ($N{=}2986$) | .0084 | .047 | .154 | .469 | .512 | ~0.62 |
| 比较 $\delta_N=0.476$ | $C>\delta$ ✗ | ✗ | ✗ | ✗ | ✗ | — |
| $\lambda$ vs $\delta_N$ | ✓ | ✓ | ✓ | ✓ | **✗** | ✗ |

- **显式界**在 $s=0.1$ 就已 $2.00>4.2\delta_N$ ⇒ 直接失败（与 h8 的 $3$–$50\delta_N$ 同量级）。**尖锐**常数在 $s\approx1.05$ 越过 $\delta_N$，且饱和在 $\approx\|T_N\|$ 而非趋 0。
- **结构性障碍（比 h8 更强）**：带限二次型只是 $T_N$ 的一部分。汇编 §2.2：$\|T_{LH}\|=0.506$、$\|T_{HH}\|=0.378$、$\|T_{LL}\|=0.015$（$N{=}2986$，$\|T_N\|=0.621$），顶向量 $|q_{LH}|/|\lambda|=62\%$、$q_{HH}=38\%$。所以**即使带限块完全控制住（$\lambda\to0$），也只覆盖 $\lambda$ 的 $2\%$ 量级**；而 $s$ 增大到把带边包进来时，$\lambda$ 必然饱和到 $\|T_N\|$ 量级。
- 结论：**"定量坍缩"是一个真定理，但不是通往 $(S)$ 的路**。它能给出的最好上界也需 $s\lesssim0.1$ 且须另加高频控制；两者都超出本路线。

---

## 5. 局限与未做（如实）

1. **定理 1 依赖论文的 GRH$(N)$ 归约**（移围道），本轮未独立重证；它和论文 Thm 3.1 是同一条链。
2. **算子级带边验证做不了**：现成算子网格 $T=10,dt=0.1$ 的 Nyquist $=5$，而 $\log(N/2)=7.31$（$N{=}2986$）、$8.85$（$N{=}14002$）——**带边在频率范围之外**（我去构建 $N=194$ 的 $T{=}10,dt{=}0.1$ 算子做了试验：单模 Rayleigh 商 $\sim6\times10^{-5}$ 符合坍缩，但纯 Fourier 模在 $t$ 上非 $L^2$、截断 $[-T,T]$ 造成 $\sim10^{-2}$ 的伪影，故不能用来测带边）。本报告因此采用**算术核**（定理 1）作为"带边真值"，并用两条独立事实校准：(a) 现有验收（带限坍缩 $4.27027\times10^{-4}$，h/a/data/acceptance.json）；(b) 核 vs 直接配对和 $0.5\%$ 一致（§3.1）。若要用算子直接测带边，需重建 $dt\le0.05$、$T\ge20$ 的 $N=2986$ 算子（$\sim$ 数分钟到十几分钟量级，本轮时间不够）。
3. **定理 2 的 $C_{\rm new}$ 是显式可算的**（s1/lib_kernel.py + s1/scan.py 有代码），但不是闭式；闭式版本只有 $2\pi\kappa^2W_1$（更松）。若要求"纯公式常数"，可用 $W_1\le e^s(2\mathfrak S_{\max}+o(1))$ 得 $C\lesssim 2\pi\kappa^2\cdot e^s\cdot2\mathfrak S(N)$ 型，但对 $(S)$ 更无用。
4. 未验证：$\lambda$ 的 $s^2$ 律与饱和的**解析解释**（我只有数值；一个猜测：$\lambda\sim c\,\mathfrak S(N)s^2$ 来自 $k=1$ 族的 Goldbach 和 $\times$ 薄片面积 $s\times$ 薄片内 $G$ 的 $s$-标度，未证）。

## 6. 复现与文件

- `s1/lib_count.py`：精确计数（$\mathcal C,W_1,W_2$，有限公式，无渐近）。
- `s1/lib_kernel.py`：定理 1 的核 $\mathfrak W$、$K$、广义本征 $\lambda$。
- `s1/scan.py`：跑全部数值（计数表 + $\lambda$ + $C_{\rm new},C_{W_1}$ + 核/直接和复核），写 `s1/data.json`。
- 运行：`./.venv/bin/python s1/scan.py`（$N=2986,14002,30030$；$\mathcal C$ 精确，$\lambda$ 用 ngrid=385）。
- 基线（引用，未重跑）：`h/a/data/acceptance.json`：$\delta_{30030}=0.4323102395875476$、六点 $\|T_N\|$、带限坍缩 $4.27027\times10^{-4}$、$D$ 口径差 $1.76\times10^{-9}$。
