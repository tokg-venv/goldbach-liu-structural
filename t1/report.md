# t1/report.md — $(S)$ 的强度分析：它是不是渐近平凡的？

**任务** task-68（最高优先级）。**执行** t1。**日期** 2026-11-27。**写入目录** t1/。
**口径** 论文原文 \`liu-goldbach.txt\`（下称"论文"，行号即该 txt 行号）：Hypothesis S（L173-178）、(1.7)（L173-176）、Theorem 1.1（L182-188）、§2.4.3（L557-577）、(2.26)-(2.29)（L578-606）、Theorem 6.1（L1772-1810）、Lemma 7.5（L2637-2655）、Theorem 7.1（L2599-2632）、Theorem 1.1 的证明（L2656-2673）、Appendix A.2（L2779-2824）。
**数据口径** $N$ 与 $\bar c=\|T_N\|/\delta_N$ 取已验收的论文口径离散算子数据：\`h2/c/data/combined.csv\`（288 个去重 $N$，$N\in[2986,700006]$）+ \`h/a/data/scan_*.jsonl\`（新增点；$N=999958$ 沿用 h/a 引用的 prior 值 1.0791）。$\mathfrak S(N)$ 由 $N$ 的素因子分解**精确重算**（$2C_2=1.3203236316937391\ldots$）；$\delta_N=\sqrt{\mathfrak S/N}(\log N)^{3/2}$；验收 $\delta_N(30030)=0.4323102395875476$ **逐位复现（差 0）**。
**分级**：【已证】=从前提出发的数学推导；【数值】=可复现数值（含口径与误差）；【判定】=依据前述证据的判断；【推测】=外推。

---

## 0. 结论先行（判决）

> **【判定】lead 的猜测"$(S)$ 渐近平凡"按字面意义与可证明意义均不成立（否证）。**
> 但 lead 观察中有一个**正确的内核**，它值得单独写成一条结论（对项目既有表述的重要修正）。分开说：

**(1) 否证的核心：$\Theta\to\infty$ 推不出 $(S)$ 自动成立。**
$(S)(h)$ 的精确形式是（论文 (2.28)，L589-593）
$$\boxed{(S)(h)\iff \|T_N\|\le \frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}}\iff \bar c_N\le \Theta(\eta_N):=\frac{1}{2\sqrt{\eta_N(1-\eta_N)}}} .$$
$\Theta\to\infty$ 只说明**相对 $\delta_N$ 的门槛**变大；$(S)$ 是否成立还要看 $\bar c_N=\|T_N\|/\delta_N$ 本身。而论文已有的 GRH 上界 (2.24)（L557-559）只给 $\|T_N\|\le\|T_N\|_{\rm HS}\ll(\log N)^2$，换算成 $\bar c$ 的界与 $(S)$ 门槛之比恰为
$$\frac{\text{GRH 上界}}{(S)\text{ 门槛}}=2Ch(N)(\log N)^2\frac{\sqrt{1-\eta_N}}{\mathfrak S(N)}\ \xrightarrow[N\to\infty]{}\ \infty\qquad(\text{对任意 }h\to\infty),$$
（用论文 (2.29) 自己用的 $\mathfrak S(N)\ll\log\log N$）。数值：$C=1$、最坏族 $N=2p$、$h=\log\log N$ 时该比值为 $316\,(N=2.2\times10^4)$、$462\,(9\times10^4)$、$754\,(10^6)$、$1497\,(10^8)$、$2519\,(10^{10})$（图 `t1/fig4_GRH_gap.svg`）。**所以 GRH 加论文已有界对任何 $h\to\infty$ 都推不出 $(S)$，$(S)$ 不是渐近平凡的。**

**(2) 更根本的：$(S)$ 的最小充分形式是一个真正的渐近算术命题。**
由 (2.28) 直接改写（本报告 §2 推导，并与论文 L2651-2654 一致）：记 $G:=\mathfrak S/\delta_N=\sqrt{N\mathfrak S}/(\log N)^{3/2}\to\infty$，
$$(S)(h)\iff h(N)\le h_{\rm crit}(N):=G(N)\,t_{\max}(\bar c_N),\qquad t_{\max}(c)=\begin{cases}\tfrac12,&c\le1\\ \sqrt{\tfrac12\bigl(1-\sqrt{1-c^{-2}}\bigr)},&c>1\end{cases}$$
于是
$$\boxed{\exists h\to\infty\ \text{使 }(S)(h)\text{ 对所有充分大 }N\text{ 成立}\iff \bar c_N=o(G(N))\iff \|T_N\|=o(\mathfrak S(N)).}$$
沿 $\mathfrak S$ 最小的族 $N=2p$（$\mathfrak S=2C_2$ 固定），$(S)$ 要求 $\|T_{2p}\|\le 2C_2/(2h\sqrt{1-\eta})\to0$——**要求算子范数趋于 0**；而 GRH 只给 $(\log N)^2$（发散）。所以 $(S)$ 不能被"有限范围估计"替代：它是关于 $N\to\infty$ 的算子范数衰减命题——**一个一致于 $N$ 的新算术输入**；项目结构结果 §9.4 在其考察的路线上把它定位为 level of distribution 型输入（限定见 §6 第 5 条）。"有限范围 + 渐近论证、不需 level of distribution"的推论不成立。

**(3) lead 观察的正确内核（重要修正）：$(S)$ 的"最紧形式"不是定理需要的，最小目标 $\|T_N\|=o(\mathfrak S)$ 比 $\bar c=O(1)$ 弱得多。**
- 常被引用的"最紧 $(S)$"是 $\eta=1/4$，即 $\bar c\le\Theta(1/4)=2/\sqrt3=1.1547$（$h$ 无关的普适下界；注意 $\Theta$ 在 $(0,1/4]$ 上递减）。**这不是 Theorem 1.1 所必需的**。
- Theorem 1.1 只需要**某一个** $h\to\infty$ 的 $(S)(h)$；$h$ 越慢，假设越弱、误差 $O(\mathfrak S/h)$ 越差但仍 $=o(\mathfrak S)$。最弱形式恰为 $\|T_N\|=o(\mathfrak S)$——**无需 $\bar c$ 有界，允许 $\bar c$ 以 $o(\sqrt N/\mathrm{polylog})$ 的速度增长**。项目里 s3 §5.4 写的"要证 $(S)$ 需要 $\|T_N\|=O(\delta_N)$，即 $\bar c=O(1)$"**过强了**：那是充分条件，不是必要条件。
- 数值上（【数值】）：取 $h=\log\log N$，论文自身适用范围 $N>e^{10}\approx22026.47$ 内共 34 个抽样点，**34/34 全部 PASS**（最坏 $\rho=\bar c/\Theta=0.9635$，$N=90014$，余量 3.4%）；失败只出现在 $N<e^{10}$（10 个可行点，最大 $\rho=1.478$ 在 $N=13862$；且所列 $N=2986/4006/10006$ 处 $h=\log\log N$ 连 (1.7) 的 $\eta\le1/4$ 都不满足，假设本身不适用）。
- **但这个数值相容性不是证明**：它等价于（或强于）一个未证的渐近算子范数界。

**(4) lead 具体数字的逐条核对**（详见 §4）

| lead 的说法 | 论文/核算 | 判定 |
|---|---|---|
| "$\Theta$ 最小 $1$（$\eta=1/2$）" | Hypothesis S 要求 $\eta\le1/4$（(1.7)）；Theorem 6.1 的字典要求 $0<\eta<1/2$。在可容许区间 $(0,1/4]$ 上 $\Theta$ 递减，$\min\Theta=\Theta(1/4)=2/\sqrt3=1.1547$。$\eta=1/2$ **不可容许**（同时字典失效）。 | 修正 |
| "$h=\log\log N\Rightarrow\eta_N\to0\Rightarrow\Theta\to\infty\Rightarrow(S)$ 渐近平凡" | 前两步正确（$h=\log\log N$ 时 $\eta_N\to0$，$\Theta\to\infty$）；最后一步**推理错误**：$(S)$ 是 $\bar c_N\le\Theta$，不是 $\Theta\ge$ 常数。$\bar c$ 的已有上界（GRH/HS）比 $\Theta$ 大 $2h(\log N)^2/\mathfrak S\to\infty$ 倍。 | **否证** |
| "$N=2986$：$\Theta=1.01$ vs $\bar c=1.30$（违反）" | $\eta_{\log\log}(2986)=0.5616>1/4$，$(S)$ 在此 $N$ 不适用（且 $>1/2$，字典 (2.28) 也失效）；$N=2986<e^{10}$ 在论文适用范围之外（$N>e^{10}$：L130、L622、L2599、A.1）；$(S)$ 是渐近命题，"有限个点失败"不构成否证。**三重无效**。 | **错误** |
| "$N=90014$：$\Theta=1.91$ vs $1.845$（差 $3.5\%$）" | $\Theta=1.90985$，$\bar c=1.8402$（dt=0.05）/ $1.8447$（dt=0.1）$\Rightarrow$ **PASS**（$\rho=0.9635/0.9656$，余量 3.4-3.6%）。这是"接近失败"，不是"违反"。 | 这是 PASS |
| "$N=10^6$：$\Theta=4.27$；$N=10^{10}$：$\Theta=196$（完全平凡）" | $N=10^6$：$2p$ 族 $\Theta=4.29$；$N=10^6=2^6 5^6$（$\mathfrak S=1.7604$）$\Theta=4.95$。$N=10^{10}=2^{10}5^{10}$（$\mathfrak S=1.7604$）$\Theta=191.4$；$2p$ 族（$\mathfrak S=1.3203$）$\Theta=165.8$。**$\Theta\to\infty$ 正确；"完全平凡"不成立**（见 (1)(2)）。 | 数字≈对，判读错 |
| "真正内容只在过渡区间 $N\in[10^3,10^6]$" | (a) $10^3$--$e^{10}$ 在论文适用范围外（$N>e^{10}$ 是构造与 Lemma 6.4 的硬性要求）；(b) 上端方向相反：若 $\bar c$ 有界，$N\gg10^5$ 后余量随 $\sqrt N$ 增长，风险区是 $[e^{10},\sim10^5]$，不是到 $10^6$；(c)"内容有限"只是**条件于 $\bar c=O(1)$** 的数值事实，而 $\bar c=O(1)$ 恰是未证的硬输入（见 §5）。 | 作为数学判断**错误**；作为数值风险区描述，修正端点后基本正确 |

---

## 1. 论文 $(S)$ 的精读：$h$ 的身份与量词（任务 1）

### 1.1 原文（逐字）

**Hypothesis S**（L173-178）：
> "Fix beforehand a positive function $h(N)\to\infty$ such that, eventually,
> $$\eta_N=\frac{h^2(N)(\log N)^3}{N\mathfrak S(N)}\le\frac14. \tag{1.7}$$
> For every sufficiently large even $N$ satisfying GRH($N$), the function $X_N(q)$ has no zeros in $\Re q>1-\eta_N$."

**Theorem 1.1**（L182-188）：
> "Assume GRH($N$) for every sufficiently large even $N$, and Hypothesis S **with the prescribed function $h$**. Then
> $$G(N)=c_\varphi\mathfrak S(N)+O_\varphi\!\Bigl(\frac{\mathfrak S(N)}{h(N)}\Bigr). \tag{1.8}$$
> In particular, $G(N)\sim c_\varphi\mathfrak S(N)$. **The implied constant is independent of $N$ and $h$.**"

Theorem 1.1 证明（L2662）："Here $h$ is **fixed in advance**."；L2671-2673："Its implied constant depends only on $\phi$; **the required lower bound on $N$ may depend on** the admissibility and growth of $h$."
Appendix A.2（L2779-2824）把量词写得更死："For each fixed $c>0$, **preassign** a positive $h_c$ on the even integers, tending to infinity and satisfying (A.4) eventually."；"The eventual hypotheses assert these conditions for all sufficiently large even $N$ satisfying GRH($N$), with lower bounds $N_0(c)$ and $N_0(c,h_c)$ on $N$. Neither these lower bounds nor the admissibility and divergence of $h_c$ need be uniform in $c$."
另：R 蕴含每个可容许 $h$ 的 S（L195, L2680-2681）。

### 1.2 读法（回答"自由参数还是给定函数？量词？"）

- **$h$ 是预先固定的自由函数**：论文允许使用者**任选**一个正函数 $h(N)\to\infty$（只要求 (1.7) 最终满足，即 $\eta\le1/4$）。$h$ 不是由数据决定的，也不是某个特定的"自然"函数；$\log\log N$ 只是**一个具体选择**（本项目一贯用的），论文从未指定它。注意 $\eta_N=h^2(\log N)^3/(N\mathfrak S)$ 与 $N$ 的算术（$\mathfrak S(N)$）有关，所以同一 $h$ 在不同 $N$ 处可行性不同（例：$N=2986$ 处 $h=\log\log N$ 使 $\eta=0.5616>1/4$ 不可行，而 $N=3000$ 处可行）。"可行"只是逐点性质，(1.7) 只要求**最终**可行。
- **量词结构**：外层是"对每个预先给定的可容许 $h$"（Theorem 1.1 对每个这样的 $h$ 一致成立，常数与 $h$ 无关；$N$ 的下界可依赖 $h$）；内层是"对每个充分大的偶数 $N$ 且 GRH($N$)"。因此 $(S)$ 不是一个单独的命题，而是**一族命题 $\{(S)(h)\}_h$**。既不是"存在 $h$"（那是推论层面的最弱用法），也不是"对所有 $h$"（更强的 $h$ 使假设更强）。
- **$h$ 不是自由变量，而是零自由宽度的重新参数化**：由 (2.26)-(2.27)（L578-588），对任意零自由宽度 $\eta_N$，
$$\frac{|G(N)-c_\phi\mathfrak S(N)|}{c_\phi\mathfrak S(N)}\ll_\phi\sqrt{\frac{(\log N)^3}{N\eta_N\mathfrak S(N)}};$$
要误差 $o(1)$ 只需 $N\eta_N\mathfrak S(N)/(\log N)^3\to\infty$；把该量写成 $h(N)^2$ 就得到 (1.7) 的尺度。故
$$h(N)^2=\frac{N\eta_N\mathfrak S(N)}{(\log N)^3}\iff \eta_N=\frac{h^2(\log N)^3}{N\mathfrak S(N)} .$$
$h$ 越大 $\Rightarrow$ 要求的零自由区域越宽（假设越强）$\Rightarrow$ 误差 $O(\mathfrak S/h)$ 越好。**"为什么论文需要 $h\to\infty$"**：只是为了误差 $=o(\mathfrak S)$（即 $G\sim c_\phi\mathfrak S$）；$h$ 的增长率就是误差率的倒数，任意慢的 $h\to\infty$ 都够用（这是任务 2 的答案，详见 §3）。

---

## 2. 精确等价链与临界曲线（本报告的推导；任务 3 的框架）

把 Theorem 6.1（L1772-1777）：
$$X_N(q)\ne0\ (\Re q>1-\eta)\iff \|T_N\|\le\frac{\delta_N}{2\sqrt{\eta(1-\eta)}},\qquad 0<\eta<\tfrac12$$
代入 (1.7)，并记 $\bar c_N=\|T_N\|/\delta_N$、$G_N=\mathfrak S(N)/\delta_N=\sqrt{N\mathfrak S(N)}/(\log N)^{3/2}$、$\tau_N=h(N)/G_N$（于是 $\eta_N=\tau_N^2$），得到**精确恒等式**（与论文 (2.28) 逐字一致）：
$$\Theta(\eta_N)=\frac{1}{2\sqrt{\eta_N(1-\eta_N)}}=\frac{G_N}{2h(N)\sqrt{1-\eta_N}},\qquad (S)(h)\iff \bar c_N\le\Theta(\eta_N)\iff h(N)\le G_N\,t_{\max}(\bar c_N).$$
其中 $t_{\max}(c)$ 由 $2c\,t\sqrt{1-t^2}=1$ 的小根给出（$t\le1/2$ 自动满足 $\eta\le1/4$）：
$$t_{\max}(c)=\frac12\ (c\le1),\qquad t_{\max}(c)=\sqrt{\frac12\Bigl(1-\sqrt{1-c^{-2}}\Bigr)}\ (c>1).$$
数值验证（本报告脚本 \`t1/analyze.py\` + \`t1/plot.py\`，$N=90014$）：$h_{\rm crit}=8.9475\times t_{\max}(1.8402)=2.53501$；把它代回 $\eta=h_{\rm crit}^2(\log N)^3/(N\mathfrak S)=0.08027$，$\Theta=1.84019=\bar c$ ——恒等式成立（$10^{-5}$ 级）。与 s3 §5.2 独立算出的 $h_{\max}(90014)=2.535$ 逐位一致。

**由等价链立刻得到两条推论**（§5 的判决根据）：

**(C1) 对给定 $h$，$(S)(h)$ 的渐近强度 = 对 $\bar c$ 的界**：$h=\log\log N$ 时
$$(S)(h)\iff \bar c_N\le \frac{\sqrt{N\mathfrak S(N)}}{2(\log\log N)(\log N)^{3/2}\sqrt{1-\eta_N}}.$$
右边 $\sim\sqrt N/\mathrm{polylog}\to\infty$；**若 $\bar c_N$ 有界（数值上 $\approx1.1$--1.85），则 $h=\log\log N$ 的 $(S)$ 对所有充分大 $N$ 成立**。这就是 lead 直觉的正确内核——但注意前提是 $\bar c$ 有界，而这正是未证的硬输入，见 §5。

**(C2) 最弱形式**：$\exists h\to\infty$ 使 $(S)(h)$ 最终成立 $\iff \bar c_N=o(G_N)\iff\|T_N\|=o(\mathfrak S(N))$。
证明：若 $\bar c=o(G)$，取 $h_N=\sqrt{G_N t_{\max}(\bar c_N)}$，则 $h\to\infty$ 且（对大 $N$）$h\le G t_{\max}$、$\eta=(h/G)^2\le1/4$，故 $(S)(h)$ 成立；反之若某个 $h\to\infty$ 的 $(S)$ 成立，则 $h\le Gt_{\max}$，而 $t_{\max}(c)\ge1/(2\max(1,c))$，故 $G/(2\max(1,\bar c))\ge h\to\infty$，即 $\max(1,\bar c)=o(G)$，即 $\bar c=o(G)$。
沿 $N=2p$（$\mathfrak S=2C_2$）：$(S)$ 要求 $\|T_{2p}\|\le 2C_2/(2h\sqrt{1-\eta})\to0$。$\square$
（说明：这是**存在性**等价；要把它变成 Theorem 1.1 所需的"预先给定显式函数 $h$"，需要一个显式的 $\bar c$ 上界/速率，本报告不声称有。）

---

## 3. 误差项对 $h$ 的依赖（任务 2）

- Theorem 7.1（L2599-2632）：对每个偶数 $N>e^{10}$ 且 GRH($N$)，**精确恒等式**
$$c_\phi\mathfrak S(N)-G(N)=\langle T_Nv_N,v_N\rangle,\qquad |G(N)-c_\phi\mathfrak S(N)|\le Q_N\|T_N\|,\ Q_N=\|v_N\|^2\ll_\phi1 .$$
误差唯一依赖 $T_N$ 的地方就是 $\|T_N\|$；$h$ 不进入恒等式。
- 若已知零自由宽度 $\eta_N$，Theorem 6.1 给 $\|T_N\|\le\delta_N/(2\sqrt{\eta_N(1-\eta_N)})$，于是（Lemma 7.5，L2637-2655）
$$|G-c_\phi\mathfrak S|\ll_\phi c_\phi\mathfrak S\cdot\sqrt{\frac{(\log N)^3}{N\eta_N\mathfrak S(N)}}=\frac{c_\phi\mathfrak S}{h}\quad\text{（用 (1.7)）}.$$
- Theorem 1.1 证明（L2662-2670）：$\|T_N\|\le\mathfrak S/(2h\sqrt{1-\eta_N})\le\mathfrak S/(\sqrt3\,h)$，故误差 $\le Q_N\|T_N\|\ll_\phi\mathfrak S/h$。
- **单调关系**：$h$ 越大 $\Rightarrow$ 要求 $\|T_N\|\le\mathfrak S/(2h\sqrt{1-\eta})$ 越紧（相对 $\delta_N$ 的门槛 $\Theta\approx G/(2h)$ 越大）$\Rightarrow$ 假设越强、误差越好。**$h\to\infty$ 是"误差 $o(\mathfrak S)$"与"$(S)$ 尽可能弱"之间的全部自由度**；论文只需某个 $h\to\infty$，所以"用最慢的 $h$"给出最弱的充分假设（即 (C2)）。
- 论文用 (2.29)（L597-604）量化了相对 GRH 的增益：$\eta_N/\eta_N^{\rm GRH}\asymp h^2(\log N)^4/\mathfrak S^2\to\infty$（用 $\mathfrak S(N)\ll\log\log N$）。即 $(S)$ 要求零自由区域比 GRH 基线宽出 $h^2(\log N)^4/\mathfrak S^2$ 倍。**这也说明 $(S)$ 的强度随 $h$ 单调**。

---

## 4. 数值核实（任务 3）：$\Theta(\eta_N(h))$ vs $\bar c$，最紧 $N$，随 $h$ 的变化

### 4.1 数据与验收

288 个去重 $N$（$2986$--$700006$；$999958$ 用 h/a 引用值单独列出），$\mathfrak S(N)$ 由因子分解精确重算，$\delta_N$ 定义如 (1.5)。验收：

| 判据 | 目标 | 实测 | 判定 |
|---|---|---|---|
| $\delta_N(30030)$ | 0.4323102395875476 | 0.4323102395875476（差 0） | PASS |
| 六点基线 $\|T_N\|$（2986/4006/10006/14002/22054/30030） | 0.62103/0.55377/0.37165/0.33817/0.28433/0.34845 | 0.621032/0.553832/0.371649/0.338171/0.284334/0.348451（4006、14002 用 s3 §1 的 dt=0.1 独立重测值；csv 的 dt=0.2 值给 0.54793/0.34267，差 1.1%/1.3%，属 dt=0.2 系统差） | PASS |
| 六点 $\bar c=\|T_N\|/\delta_N$ | — | 1.30437/1.27647/1.15724/1.18049/1.16180/0.80602 | — |

$\bar c$ 的总体【数值】：288 点 mean $1.1235$、median $1.1202$、std $0.1738$、range $[0.699,1.840]$；$2p$ 族（$n=145$，$\mathfrak S$ 受控）mean $1.2031$、median $1.1962$、std $0.1400$、max $1.8402$。**无随 $N$ 的增长趋势**（与 h/a：$\log$-$\log$ 斜率 $-0.0159\pm0.0099$；s3：分布平稳、$H_{\rm conv}$ 被排除）。测量系统差：$T=10\to20$ 使 $\bar c$ $+1.2$--$1.9\%$，dt $0.1\to0.05$ 使 $-0.24\%$（h/a §5）。

### 4.2 $h=\log\log N$：逐点比较（图 1、图 1b）

图：\`t1/fig1_cbar_Theta_vs_N.svg\`（$\bar c$ 与 $\Theta$ vs $N$；橙线为最坏族 $\mathfrak S=2C_2$ 的 $\Theta_{\min}$ 下包络）、\`t1/fig1b_rho_vs_N.svg\`（$\rho=\bar c/\Theta$）。

| 事实 | 数值 |
|---|---|
| 论文范围（$N>e^{10}$）内抽样点数 / 其中 $\eta_{\log\log}\le1/4$ 可行数 | 34 / **34**（自动可行） |
| 其中 $(S)(h=\log\log N)$ 失败数 | **0** |
| 最坏 $\rho$（最紧 $N$） | $\rho=0.9635$ @ $N=90014$（dt=0.05；dt=0.1 给 $\bar c=1.8447$，$\rho=0.9656$）；次紧：$N=26374$（0.9420）、$N=24098$（0.9418）、$N=31718$（0.9081）、$N=22054$（0.8968） |
| 全部可行点中的失败 | 10 个，**全部 $N<e^{10}$**（$N=13862$ 最坏，$\rho=1.4779$，$\bar c=1.752$；其余 14002、14158、16034、20002、20014、20078、20662、22006、6198），最大失败 $N=22006<e^{10}=22026.47$ |
| 所列 $N=2986/4006/10006$ 处 $h=\log\log N$ | $\eta>1/4$（$0.5616/0.4829/0.2916$），**假设在该 $N$ 不适用**（且 2986、4006 处 $\eta>1/2$，字典 (2.28) 也失效） |
| 补充点 $N=999958$（h/a 引用 prior 值 $\bar c=1.0791$） | $\Theta=4.2905$，$\rho=0.2515$（PASS） |

**关键点**：lead 引用的两个"违反"都不是违反——$N=2986$ 处 h 不可容许、$N$ 在适用范围外、且有限点不能否证渐近命题；$N=90014$ 处 $\bar c<\Theta$，是 PASS 且最紧。$N=90014$ 恰好也是 n0 认证的 $(R)$ 反例点（$\|T_N\|>\delta_N$，余量 32.54%）——这正好说明 $(R)\Rightarrow(S)$ 而非相反：$R$ 在这一点失败，但更弱的 $S$ 仍成立（$\bar c=1.84<1.91$）。

### 4.3 最紧 $N$ 与随 $h$ 的变化（图 2、图 3）

- 临界曲线 $h_{\rm crit}(N)=G_Nt_{\max}(\bar c_N)$（图 2，\`t1/fig2_hcrit_vs_N.svg\`）：$(S)(h)$ 在 $N$ 成立 $\iff h(N)\le h_{\rm crit}(N)$。$h_{\rm crit}$ 随 $N$ 大致 $\sim\sqrt N/\mathrm{polylog}$ 上升，但在 $\bar c$ 的高涨落点（如 90014）出现深谷。
- **最紧 $N$（$h=\log\log N$）**：$N_*=90014$，$h_{\rm crit}=2.535$ vs $h_{\log\log}=2.434$（比值 $0.9603$；即余量 4.0%）。它是 288 点中 $\bar c$ 的 $\sim4$–$5\sigma$ 离群点（按 mean $1.1235$、std $0.1738$ 算约 $4.1\sigma$；n0/h/a 记 ~5σ；$\bar c=1.84$，邻点 90026 只有 1.354，$\rho=0.709$）。
- **随 $h$ 的尺度变化**（图 3，\`t1/fig3_ccrit_vs_N.svg\`）：对 $h=c\cdot\log\log N$，定义 $c_{\rm crit}(N)=h_{\rm crit}(N)/\log\log N$；则 $(S)$ 在 $N$ 成立 $\iff c\le c_{\rm crit}(N)$。论文范围 34 点中
$$\min c_{\rm crit}=1.0414\ (N=90014),$$
故：$c\le1.0414$ 时论文范围内**全部**点通过；$c>1.0414$ 时 $N=90014$ 首先失败；$c$ 再增大到个别点的可行上限（$\eta>1/4$）后，最紧点跳到 $N=26374$（$c_{\rm crit}=1.0789$）、$N=24098$、$N=22054$（其可行上限 $G/(2\log\log N)=1.1715$ 最小）等。**即"最紧 $N$"由 $\bar c$ 的极端涨落与 (1.7) 的可行性交界共同决定，不是一个固定的 $N$。**
- **换更慢的 $h$**（论文允许；用于最弱 $(S)$）：$h=0.88(\log N)^{1/40}$ 时论文范围最坏 $\rho=0.412$；$h=\log\log\log N$ 时最坏 $\rho=0.371$；失败集更小、余量更大。

### 4.4 "条件于 $\bar c\le C$"的过渡区间（回答 lead 的"过渡区间"）

若存在常数 $C$ 使所有大 $N$ 有 $\bar c_N\le C$，则 $h=\log\log N$ 的 $(S)$ 对所有 $N\ge N(C)$ 成立。用最坏族 $\mathfrak S=2C_2$ 解 $\Theta_{\min}(N)=C$（图 1 橙线）：

| $C$ | 1.2（$\approx$ 中位数） | 1.5 | **1.845（观测 $\sup\bar c$）** | 2.0 | 3.0 |
|---|---|---|---|---|---|
| $N(C)$ | $2.20\times10^4$（=范围起点） | $3.91\times10^4$ | $8.03\times10^4$ | $1.05\times10^5$ | $3.61\times10^5$ |

所以**若 $\bar c$ 有界，风险区是 $[e^{10},\sim10^5]$**（而不是 lead 说的 $[10^3,10^6]$：下端在论文范围外、上端余量随 $\sqrt N$ 增长）。典型值（中位数 1.2）时"过渡区"根本不存在，风险完全由极端涨落（90014 这类点）造成。**但"$\bar c$ 有界"本身未证**，见 §5。

---

## 5. 关键判断：$(S)$ 是否渐近平凡？（任务 4；否证）

### 5.1 两个必须区分的"渐近平凡"

- **意义 A（可证明的平凡性）**：$(S)$ 对所有大 $N$ 自动成立/由已有定理推出/不需要新的算术输入。
- **意义 B（相对门槛变宽）**：$\Theta(\eta_{\log\log N})\to\infty$，故 $(S)$ 的**相对门槛**随 $N$ 变宽；若 $\bar c$ 有界则确实最终自动成立。

lead 的论证从 B 跳到 A，这是**非逻辑蕴含**。正确的说法是：

> **【已证】命题 5.1（GRH 已有界不足以推出 $(S)$）** 设 $h$ 任意可容许（$h>0,h\to\infty,\eta_N\le1/4$ 最终成立），则
> $$\frac{C(\log N)^2}{\mathfrak S(N)/(2h\sqrt{1-\eta_N})}=2Ch\sqrt{1-\eta_N}\,\frac{(\log N)^2}{\mathfrak S(N)}\xrightarrow[N\to\infty]{}\infty$$
> （用 $\mathfrak S(N)\ll\log\log N$，论文 (2.29) 同款；$C$ 为 (2.24) 的任意绝对常数）。故论文的 GRH 上界 (2.24) **对任何 $h\to\infty$ 都不能推出 $(S)$**；尤其 $h=\log\log N$ 时该比值为 $316$--$3838$（$N=2.2\times10^4$--$10^{12}$，$C=1$，$\mathfrak S=2C_2$）。【数值】

> **【已证】命题 5.2（最小充分形式是算子范数衰减）** $\exists h\to\infty$ 使 $(S)(h)$ 最终成立 $\iff\|T_N\|=o(\mathfrak S(N))$（§2 (C2)）。特别沿 $N=2p$（$\mathfrak S=2C_2$）要求 $\|T_{2p}\|\to0$。GRH 只给 $\|T_N\|\ll(\log N)^2$。$\square$

因此：**$(S)$ 在意义 A 下不是渐近平凡的**。它是真正的渐近算术命题，且与"$\|T_N\|=o(\mathfrak S)$"精确等价，不能由有限范围估计代替，也不由 GRH 蕴含。论文自己（L576-577）也写："This available norm bound is too large to make the Goldbach error smaller than its main term; **S and R impose the required improvement**."

### 5.2 lead 的推理错在哪（精确定位）

1. **归一化错误**：$\Theta$ 是 $\delta_N$ 单位下的门槛；$\delta_N=\sqrt{\mathfrak S/N}(\log N)^{3/2}\to0$。$(S)$ 的**绝对**门槛是
$$\delta_N\Theta(\eta_N)=\frac{\mathfrak S}{2h\sqrt{1-\eta_N}}\xrightarrow[\text{沿 }N=2p]{}0 .$$
"$\Theta\to\infty$"与"绝对门槛 $\to0$"同时成立，并不矛盾——真正决定 $(S)$ 难度的是后者（要算子范数趋于 0），而 $\bar c$ 是相对量。**把相对门槛的增长当成假设变弱，就是全部错误的来源。**
2. **把"$\Theta\to\infty$"当成了"$\Theta\ge\bar c$"**：$\Theta\to\infty$ 只有在已知 $\bar c$ 的增长慢于 $\Theta$（如 $\bar c=O(1)$）时才给出 $(S)$；而这恰是未证命题。
3. **无效反例**：$N=2986$ 处 $h=\log\log N$ 违反 (1.7)（$\eta=0.5616>1/4$；且 $>1/2$ 使 (2.28) 也失效），$N$ 又在 $N>e^{10}$ 之外，且有限点不能否证"对所有充分大 $N$"的命题。三重无效。
4. **把 PASS 当失败**：$N=90014$ 是 PASS（余量 3.4%，这是最紧点）。
5. **"有限范围 + 渐近论证"不成立**：$(S)$ 的等价形式是 $N\to\infty$ 的算子范数界；任何"渐近论证"要给出的正是这个界（命题 5.1 说明已有工具差一个发散因子），有限数值检查覆盖不了"所有充分大 $N$"。所以"不需要 level of distribution"的推论不成立。

### 5.3 数值上支持什么、不支持什么

【数值】所有数据都与 $(S)$（甚至与更强的 $\bar c=O(1)$）**相容**：$\bar c$ 在 $[3\times10^3,7\times10^5]$ 无增长（斜率 $-0.016\pm0.010$），分布平稳（s3 KS $p=0.34$），$h=\log\log N$ 下论文范围 34/34 通过；若把 $\bar c=O(1)$ 当作工作假设，过渡区约 $[e^{10},10^5]$ 且之后余量随 $\sqrt N$ 增长。 **但这些是"数值支持某命题"，不是"该命题渐近平凡"**；$\bar c=O(1)$ 的证明需要比 GRH 强得多的算术输入（项目结构结果 §9.4：模 $N$ 的 $\Lambda$ 在 AP 中的双侧等分布，相对精度 $\sim3\times10^{-3}$，level $>1/2$；s3 §5.4 同结论）。

---

## 6. 对李–刘定理与项目判断的含义

1. **Theorem 1.1 的逻辑不变**：$(S)$ 仍是假设。"渐近平凡"若成立，等价于 $\|T_N\|=o(\mathfrak S)$ 可被（GRH+已有工具）推出——与命题 5.1 冲突，也与论文 §2.4.3 自述冲突。因此**不存在"只需有限范围估计"的路径**。
2. **但假设的强度需要重新表述（本报告对项目的实质修正）**：
   - 常说的"最紧 $(S)$"（$\eta=1/4$，$\bar c\le2/\sqrt3=1.1547$）**不是定理所需**；数值上它逐点假（41% 全样本/59% $2p$ 族越界，s3 §5.3），但无关紧要。
   - **定理的最小充分假设是 $\|T_N\|=o(\mathfrak S(N))$**（$\iff\bar c=o(G)$），远弱于 $\bar c=O(1)$。数值上 $\bar c\approx1.1$--1.85 平稳，这个目标"在数据上"绰绰有余；难点全在证明。
   - 对具体选择 $h=\log\log N$：目标是 $\bar c_N\le\sqrt{N\mathfrak S(N)}/(2\log\log N(\log N)^{3/2}\sqrt{1-\eta_N})$。它比 $\bar c=O(1)$ 弱约 $\sqrt N/\mathrm{polylog}$ 倍，但仍**超出 GRH 已有界**（命题 5.1：需要把 (2.24) 的 $(\log N)^2$ 压到 $o(1)$ 量级，因子 $2h(\log N)^2/\mathfrak S\to\infty$）。所以 s3 §5.4 的"差一个 $\sqrt N$ 级输入"应改为："对 $h=\log\log N$ 的版本是差一个 $(\log N)^2h/\mathfrak S$ 级的（无界但对数级）改进；对最弱形式（任意慢 $h$）则要求 $\|T_N\|=o(\mathfrak S)$，仍是 $\sqrt N$ 级相消（$\bar c$ 允许涨到 $o(\sqrt N/\mathrm{polylog})$）。"——**无论哪种，都超出 GRH 已知能力，仍是 level of distribution 型的算术输入**。
3. **$(R)$ 的结果不受影响**：n0 认证的 $\|T_{90014}\|>\delta_{90014}$ 与本报告一致（$\bar c=1.84>1$）；$R\Rightarrow S$，所以 $R$ 的失败与 $S$ 的成立相容。本报告**不声称** $(S)$ 为真或为假。
4. **给后续任务的定量目标**（若继续攻 $(S)$）：最值得证的目标是
$$\|T_N\|=o(\mathfrak S(N))\quad(\text{或等价的 }\bar c=o(G)),$$
而不是 $\bar c=O(1)$；在 $N\in[e^{10},7\times10^5]$ 上这个目标已有 288 点数值支持（$h=\log\log$ 全部通过、最坏余量 3.4%），**有限验证到 $7\times10^5$ 不构成证明**。

5. **若仍要证明 $(S)$（或最小形式），缺的是什么——清单**：
   - **（必要且充分）** 一个最终成立的算子范数界 $\|T_N\|\le\mathfrak S(N)/(2h(N)\sqrt{1-\eta_N})$（某个显式 $h\to\infty$），等价于 $\bar c_N=o(G_N)$；
   - 由一个**一致于 $N$ 的解析/算术估计**给出，且沿最坏族 $N=2p$ 必须 $\to0$；论文现有 (2.24) 只给 $\ll(\log N)^2$，差距是发散因子 $2h(\log N)^2/\mathfrak S$；
   - 不能由有限个 $N$ 的数值检查推出（命题是"对所有充分大 $N$"）；也不能由 GRH 单独推出（命题 5.1）；
   - 项目结构结果（`docs/paper-Li-Liu-structural.md` §9.4；s3 §5.4）定位的缺口是：模 $N$ 算术级数中 $\Lambda$ 的**超 GRH（level $>1/2$）双侧等分布**（相对精度 $\sim3\times10^{-3}$）。本报告不需要、也不声称这个定位是唯一可能路径——但**没有任何已知输入**能给出上述范数界。

---

## 7. 若"渐近平凡"为真会推出什么？（假设检验，任务 4 的后半）

若 $(S)$ 渐近平凡（意义 A），则由 Theorem 1.1 得到无额外算术输入的 Goldbach 渐近——但由命题 5.2，这等价于 $\|T_N\|=o(\mathfrak S)$ 可证，而论文自己的 (2.24) 只给 $(\log N)^2$ 且 §2.4.3 明确说 S/R 需要"the required improvement"。两条路只可能有一条成立：
- 要么论文的 GRH 基线估计不是最优、存在一个不需要新算术输入的更好估计（这将推翻论文 §2.4.3 的自述与项目结构结果 §9.4；本报告未发现任何迹象）；
- 要么 $(S)$ 确实含新的算术内容（当前证据支持这一条）。
**所以 lead 设想的"重大发现"没有发生**；但"假设比通常认为的弱得多"这一半是对的，已由 (C2) 精确化。

---

## 8. 诚实边界与分级

| 结论 | 级别 |
|---|---|
| 等价链 $(S)(h)\iff\bar c\le\Theta\iff h\le h_{\rm crit}(N)$；(2.28) 逐字复现，数值验证到 $10^{-5}$ | 【已证】+【数值】 |
| $\exists h\to\infty$ 使 $(S)$ 最终成立 $\iff\|T_N\|=o(\mathfrak S)$ | 【已证】（§2 (C2)） |
| GRH 已有界 (2.24) 与 $(S)$ 门槛之比 $2h(\log N)^2\sqrt{1-\eta}/\mathfrak S\to\infty$，任何 $h\to\infty$ 都推不出 $(S)$ | 【已证】（用 $\mathfrak S\ll\log\log N$，论文 (2.29) 同款） |
| lead 的四个具体判断（$\Theta$ 下界 1、$N=2986$ 违反、$90014$ 差 3.5%、$10^{10}$ 平凡）逐条为修正/错误 | 【已证】+【数值】 |
| $h=\log\log N$：论文范围 34/34 PASS，最坏 $\rho=0.9635$ @90014；失败全在 $N<e^{10}$；所列 $N=2986/4006/10006$ 的 h 不可容许 | 【数值】（离散算子 $T=10$，dt=0.1/0.05；系统差 1-2%；$N$ 只到 $7\times10^5$） |
| 过渡区的条件表述 $N(C)$ 表（$C=1.845\Rightarrow N\approx8\times10^4$） | 【数值】+【条件命题】（前件"$\bar c\le C$"未证） |
| $(S)$ 为真/为假；$\bar c$ 有界；level of distribution 的必要性（除引用项目结构结果外） | **不声称** |
| 论文本身只在 $N>e^{10}$、GRH($N$) 下陈述；数值管线是离散化（非严格区间算子界；严格认证见 n0/rig2） | 口径声明 |

**未做**：把 $N$ 推到 $10^6$ 以上（现有数据最大 700006，另有 999958 引用点）；$T=40$ 或 dt=0.025 的收敛检查（既有 1-2% 系统差已足够本报告的判读，因为所有结论差异都远大于该噪声）；严格区间算术的算子范数上界（本报告的 $\bar c$ 是数值而非认证）。

---

## 9. 复现

    cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
    ./.venv/bin/python t1/analyze.py     # → t1/out/analysis.json, t1/out/records.json（验收、族、临界曲线、渐近比较）
    ./.venv/bin/python t1/plot.py        # → t1/fig1*.svg, t1/fig2_hcrit_vs_N.svg, t1/fig3_ccrit_vs_N.svg, t1/fig4_GRH_gap.svg

**文件**：\`t1/report.md\`（本报告）、\`t1/analyze.py\`、\`t1/plot.py\`、\`t1/out/analysis.json\`、\`t1/out/records.json\`、\`t1/fig1_cbar_Theta_vs_N.svg\`、\`t1/fig1b_rho_vs_N.svg\`、\`t1/fig2_hcrit_vs_N.svg\`、\`t1/fig3_ccrit_vs_N.svg\`、\`t1/fig4_GRH_gap.svg\`。
**依赖**：numpy/mpmath（随项目 \`.venv\`；未装新包）。数据来自 \`h2/c/data/combined.csv\` 与 \`h/a/data/scan_*.jsonl\`（已验收的论文口径管线），本报告不重新实现算子。

---

## 10. 一句话

> **否证"$(S)$ 渐近平凡"**：$(S)(h)$ 精确等价于 $\bar c_N\le\Theta(\eta_N)$（$\Theta\to\infty$ 只是相对 $\delta_N$ 的门槛）；其绝对门槛 $\delta_N\Theta=\mathfrak S/(2h\sqrt{1-\eta})\to0$，最小充分形式是 $\|T_N\|=o(\mathfrak S)$——对任何 $h\to\infty$，论文的 GRH 上界 $(\log N)^2$ 都与该门槛差一个发散因子 $2h(\log N)^2/\mathfrak S$。所以 $(S)$ 的渐近内容不能由有限范围估计替代、也不是 GRH 的推论；它需要一个一致于 $N$ 的新算子范数界（项目结构结果 §9.4 在其路线上定位为 level of distribution 型输入）。**但 lead 的直觉有一半是对的**：定理需要的不是 $\bar c\le1.1547$ 或 $\bar c=O(1)$，而是弱得多的 $\|T_N\|=o(\mathfrak S)$；数值上（$h=\log\log N$，论文范围 $N>e^{10}$）34/34 通过、最坏余量 3.4%（$N=90014$），风险区约 $[e^{10},10^5]$、之后余量随 $\sqrt N$ 增长——**这支持 $(S)$，但不证明它**。
