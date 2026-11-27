# T 轮：$(S)$ 的精确结构、AP 归约的空洞性、以及极值风险

**2026-11-27。三个 agent。结论：$(S)$ 比我们以为的弱，但缺口比我们以为的更具体。**

---

## §T1 $(S)$ 的精确结构（否证了 lead 的"渐近平凡"猜测）

### lead 的猜测及错因
猜测：$\eta_N\to0\Rightarrow\Theta(\eta_N)\to\infty\Rightarrow(S)$ 自动成立。
**错因**：用了"$\bar c$ 有界"这个**数值观测**当已知事实。论文已证的界是 $\|T_N\|\ll(\log N)^2$，
换算后与 $(S)$ 门槛之比 $2h(\log N)^2\sqrt{1-\eta}/\mathfrak S\to\infty$（数值 $316$–$3838$）。
**根本原因**：绝对门槛 $\delta_N\Theta=\mathfrak S/(2h\sqrt{1-\eta})\to0$——
$(S)$ 要求的是**算子范数趋于 0**，不是"$\bar c$ 小于一个大数"。

### 论文的量词结构（逐字读原文 L173-178、L2662、Appendix A.2）
$h$ 是**预先固定的自由函数**：「Fix beforehand a positive function $h(N)\to\infty$ such that, eventually, $\eta_N\le1/4$」。
Theorem 1.1 对**每个**这样的 $h$ 成立，常数与 $h$ 无关。故 $(S)=\{(S)(h)\}$ 是一族假设。
误差：$|G-c_\phi\mathfrak S|\ll\mathfrak S/h$。$h\to\infty$ 只为误差 $=o(\mathfrak S)$，**任意慢的 $h$ 都够**。

### 精确等价（已证）
$$(S)(h)\iff\|T_N\|\le\frac{\mathfrak S}{2h\sqrt{1-\eta_N}}\iff\bar c\le\Theta(\eta_N)\iff h\le h_{\rm crit}(N):=G\,t_{\max}(\bar c)$$
其中 $G=\mathfrak S/\delta_N=\sqrt{N\mathfrak S}/(\log N)^{3/2}$。数值验证到 $10^{-5}$；与 s3 的 $h_{\max}(90014)=2.535$ 逐位一致。

### 实质修正：$(S)$ 比我们以为的**弱**

| 之前说 | 实际 |
|---|---|
| 需要 $\bar c=O(1)$ | ❌ 不需要（s3 §5.4 表述过强）|
| 需要最紧形式 $\bar c\le1.1547$ | ❌ 不需要 |
| **最小充分形式** | ✅ $\|T_N\|=o(\mathfrak S)$，即 $\bar c=o(G)$，允许 $\bar c$ 涨到 $o(\sqrt N/\mathrm{polylog})$ |

数值（$h=\log\log N$，$N>e^{10}$）：~~34 个抽样点 34/34 PASS~~ **此结论已被 U1/W3 推翻**——那是抽样假象。完整 $2p$ 扫描（$N\in[22028,30000]$）为 **26/418 失败（$6.2\%$）**，$2^a p$ 族 $52/495$（$10.5\%$）。正确读法是 $h$ 的上界：$\min h_{\rm crit}=1.4604$。
失败全在 $N<e^{10}$（10 个可行点，最坏 $\rho=1.478$ @13862）。

### lead 的具体数字错误
| 说法 | 实际 |
|---|---|
| $N=2986$：$\Theta=1.01$ vs $\bar c=1.30$"违反" | 三重无效：$\eta=0.5616>1/2$ 字典失效、$N<e^{10}$ 在范围外、有限点不能否证渐近命题 |
| $N=90014$"差 3.5%" | **PASS**：$\Theta=1.90985$ vs $\bar c=1.84$，$\rho=0.9635$ |
| $10^{10}$"完全平凡" | $\Theta$ 数值对但判读错（同上）|

---

## §T2 AP 归约是**空洞的**——重新定位缺口

### 正面结果（两个）
**① 精确分解**：
$$\langle T_Nv_g,v_f\rangle=\underbrace{\tfrac1N\!\sum\Lambda(m)f(\tfrac mN)[\varepsilon_+(m)-\varepsilon_-(m)]}_{\mathfrak A\ (\text{AP 项})}+\underbrace{\tfrac1\varphi\sum_m\Lambda(m)\tfrac mN fh-\sum_k\mathfrak S(kN)J(k)}_{\mathfrak M\ (\text{模型项，显式})}$$
**② 关键引理**：$C\delta_N\Rightarrow(S)$（取 $h=\mathfrak S/(4C\delta_N)\to\infty$）。
**③ 频带引理**：恒等式族恰是**单切点交叉块**，对角块在族外。

### 判决：不存在非空洞的 $\mathrm{AP}(\theta,\delta)$
$$\frac{\delta_{\rm true}}{\delta_{\rm req}}\asymp N\frac{\sqrt{b_g\log(b_gN)}}{\sqrt{\varphi\mathfrak S}\log^{3/2}N}$$
归约要求的精度比 AP 误差的**内在二阶矩尺度**还小：$\gtrsim10^2$ 倍（$b_g=1.9$）到 $10^6$ 倍以上（$b_g=3\times10^5$），
且随 $b_g$ 增大（即 $\theta\downarrow$）**无界变坏**。与 GRH 最坏界比在 $N=30030,b_g=30$ 处差 $8\times10^5$。

> **所需的 AP 假设在概率意义下为假。$(S)$ 不能由任何单点 AP 等分布推出；即使把 GRH 换成理想 AP 也不够。**

### 正确的缺口
> **恒等式的算术侧要的是两支 AP 和的"差"；单点 AP 只控每支偏差。用后者控前者需要比 AP 误差自身尺度细 $\gtrsim\sqrt{b_g}$ 倍的精度。**
> **$(S)$ 真正缺的是一个两点（双线性）$\Lambda\Lambda$ 相关估计——即 $T_N$ 的矩阵元本身。**

**这与 h2-a 独立得到的结论完全一致**（"$P$ 交叉项 $\equiv$ 短程 $\Lambda\Lambda$ 对相关，GRH 不给"）。

### t2 承认的两个缺口
(a) **对角块**不可见，数值占 $\|T_N\|$ 的 $63\%/51\%/55\%$；
(b) **模型项 $\mathfrak M$** 一般 $g$ 下未估计（Hexagon 几何 $J\equiv0$ 平凡为零，h8 的实验从未真正检验它）。

---

## §T3 极值风险：$(S)$ 渐近安全，但有唯一翻转项

### $N=90014$ 不是异常
正确的零模型是**最大值零模型**：设计一致 $E[\max]=1.621$、$q_{95}=1.760$、$p=\mathbf{1.2\%}$；
$2p$ 族 LOO $E[\max]=1.572$、$q_{95}=1.720$、$p=0.44\%$。
> **它是"上端 $\sim1\%$ 的最大值"，不是 $5\sigma$。单点 $z=4.01$ 是错误问法。**

### 重尾：无显著证据，但唯一能翻转判决
GPD 点估计 $\xi=0.17$，但 $LR(\xi=0)=0.33$–$2.17$ 全不显著，AIC 与对数正态打平，Student-$t$（$\nu=11.2$）同分。
**若 $\xi>0$ 为真**：$\sup\bar c\sim\exp(cn^\xi)$ 超多项式 $\Rightarrow$ **$(S)$ 对任何 $h$ 渐近为假**。

### $(S)$ 最紧点不是 90014
$$\text{最紧：}N=13862,\quad\bar c=1.752\ \text{vs}\ \Theta=1.186,\quad\rho=1.478$$
**在论文范围外**。论文域内最紧是下边界 $e^{10}$（$\Theta=1.295$，单点失败概率 $22\%$）。
$h=\log\log N$ 首个可容许 $N_0=13031$。

### 增长竞速：$\Theta$ 完胜
$$\frac{d\ln\Theta}{d\ln N}=0.364\text{–}0.400\qquad\text{vs}\qquad\frac{d\ln\sup\bar c}{d\ln N}=0.019\text{–}0.022$$
$\Theta$ 快 **17–21 倍** $\Rightarrow$ **$(S)$ 随 $N$ 单调变松**。

### 预测与风险
| 量 | 值 |
|---|---|
| $\sup\bar c$ 预测（$X=10^5/10^6/10^7/10^8$）| $1.90/2.02/2.13/2.24$（$\pm0.1$）|
| 失败区间 | $[1.3\times10^4,\ 3\times10^4]$ |
| 论文域内失败区间 | $[e^{10},\ 3\times10^4]$，$P(\exists\text{失败})\approx1$，预期 $56$–$79$ 个点 |
| 安全边界 $N_{\rm safe}(95\%)$ | $6.9\times10^4$ |
| 渐近风险 | **无**（$\bar c/G\to0$）|
| 任意预选 $h$ 的判据 | $h/h_{\max}\le0.46$–$0.55$；$h=\log\log N$ 只有 $0.04$（余量 $12$ 倍）|

**与 t1 的表面矛盾**：t1 的 34 个是**抽样点**，t3 说的是**整个区间的预期**。要判定需**加密扫描 $[e^{10},3\times10^4]$**。

---

## §综合结论

$$\boxed{\begin{array}{l}
(S)\ \textbf{的精确内容：}\ (S)(h)\iff\bar c\le\Theta(\eta_N)\iff h\le h_{\rm crit}(N)\\[3pt]
\textbf{最小充分形式：}\ \|T_N\|=o(\mathfrak S)\quad(\text{比 }\bar c=O(1)\ \textbf{弱得多})\\[3pt]
\textbf{渐近安全：}\ \Theta\ \text{比}\ \sup\bar c\ \text{快 }17\text{–}21\ \text{倍}\\[3pt]
\textbf{唯一风险：}\ \text{重尾 }(\xi>0)\\[3pt]
\textbf{缺的输入：}\ \text{不是 AP 等分布（t2 证明任何水平都不够），是 }\Lambda\ \text{的两点相关估计}
\end{array}}$$

## §本轮纠正的错误（第 18–19 个）

| # | 错误 | 谁纠正 |
|---|---|---|
| 18 | "$(S)$ 渐近平凡，内容只在 $[10^3,10^6]$" | **t1**（用数值观测当已知事实）|
| 19 | "缺口是 level of distribution，$\theta>1/2$" | **t2**（任何 AP 水平都不够，需两点相关）|

**这两个错误都是"把框架当结论"**——第 18 个是把数值当定理，第 19 个是把 h8 的一条路线的缺口当成全部。
