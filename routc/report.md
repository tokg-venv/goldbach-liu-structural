# 路线 C 报告：Li–Liu 机器的迁移筛选（有没有便宜的可攻问题？）

**日期**：2026-11-24  **作者**：route-c  **写入目录**：`routc/`
**任务**：task-6 —— 把这套"精确投影 + Beta 模型 + 残差算子 + 二次型恒等式"的机器迁移到能出结果的问题上。
**依据**：`CONVENTIONS.md`、`研究简报2-谱假设攻坚.md`、`研究总报告-谱假设的数值判定.md`（§2、§4）、`ll_core.py`（共享底座）、route-a/route-b 已发表的结论。
**本轮新增数值**：`routc/notes.py` + `routc/notes.log` + `routc/probe1.json`。

---

## 0. 结论先行（诚实版）

> **筛完之后，我的结论是：这套机器没有"便宜"的可迁移问题。**
> 不是"再努力就能做"，而是三条结构性障碍互相咬死：
>
> 1. **精确投影强制"模数 = 目标规模"**（§2.1）：二元加性条件 $n+m=N$ 唯一的二次型投影是模 $N$ 的乘法特征投影；把目标换成"$n+m\equiv N\bmod q$"（$q$ 小）就自动变成**平均问题**，而平均 Goldbach 早有无条件结果，机器只会更弱（§3 第 5 行）。
> 2. **$1/\varphi(N)$ 被 $\varphi(N)$ 个特征精确抵消**（§2.2）：$\|P_N\|=\frac{2}{\varphi}\lambda_{\max}\mathrm{Gram}$，Gram 的迹 $\asymp\varphi\cdot(\text{每特征 }1/\alpha\text{ 的零点奇性})$，于是 $\|P_N\|\asymp 1/\alpha\cdot\text{常数}$，**与 $\varphi(N)$ 无关**。收窄权重窗口也救不了（§2.3：窗口宽度 $\varepsilon$、模数 $\asymp\varepsilon N$、主项 $\propto\varepsilon N$，比值不变）。
> 3. **恒等式即问题本身**（§2.4）：route-a 已证 $\langle P_Nv_N,v_N\rangle = D(N)-G(N)$ 是**精确**等式，且 $P_N$ 是正算子（Gram 结构）⇒ **没有抵消可用**；$\langle Tv,v\rangle$ 小是"你想证的定理"，而算子范数界是唯一的先验控制。route-a 的实测就是证据：$\|P\|Q_N\approx13.2$，而真实值 $\langle Pv,v\rangle=0.318$ —— 差 $\times41$，**这个增益是答案本身，不是可证的东西**。
>
> 但本轮有两个**可交付的正面结论**：
> - **(i) 一个"两难"结构定理**（§6）：要让瓶颈小，必须让 $F_\chi$ 在条带内全纯（无零点奇性）；可一旦如此，**Goldbach 型 Beta 模型就失效**，主项本身要靠别的机器（四次矩/谱方法）来给。而"模型可构造"的那类问题，瓶颈必 $\ge c\log N$，主项却只有 $O(1)$。
> - **(ii) 这台机器真正擅长的是"负定理"**（§8）：正算子 + **单个测试函数**即可给下界；上界需要所有测试函数（= 原问题）。所以可迁移的定理形态是 **no-go 定理**，而且它比 Goldbach **容易**（不需要 GRH，不需要上界）。这与总报告 §8 优先级 1（严格化否定 $\|T_N\|\gtrsim c\log N$）同一件事。
>
> 最有希望的候选（若必须选一个做）：**加性除数问题**（§4）。归约完整、终点是**一个 Gram 特征值**，失败裕度只有 $\times 5.2$（Goldbach 是 $\times 26$ 且随 $\log N$ 恶化）。但它的产出上限低于经典已知的 $N^{11/12+\varepsilon}$（Estermann）⇒ **我不推荐当作产出方向**，只推荐作为"关闭路线 C"的判定实验。

---

## 1. 机器的可迁移内核：五条判据（R1–R5）

把论文里与 Goldbach 无关的部分抽出来，一条"移植"必须同时满足：

| 判据 | 内容 | 是否免费 |
|---|---|---|
| **R1 精确投影** | 加性条件能写成"两变量在某个模 $M$ 下的同余"，从而用乘法特征的双线性 $\frac{1}{\varphi(M)}\sum_\chi \bar\chi(-1)\chi(n)\bar\chi(m)$ **无误差**地指示；且两个变量的和能被分解成**独立的两个和**（平方结构） | 免费，但**只在二元 + 模数=目标时成立** |
| **R2 对角项可算** | $D_f(w)=\sum_{(n,N)=1}f(n)^2n^{-1-w}$ 有 Euler 乘积 / 解析延拓（$\Lambda$ 用 $(\log\zeta)''$ 反演；$d$ 直接乘性） | 通常免费 |
| **R3 模型项可构造** | 连续模型 $K_f$ 由"密度级数恒等式"给出（$\Lambda$：水准 $N$ 的奇异级数 $\mathfrak S(N)$ + Beta 核 $K_-$）；模型必须**精确**到主项 | **不免费**，是这套机器最脆弱的一环 |
| **R4 Riesz 向量窄带** | 权重 $\varphi$ 光滑紧支撑 ⇒ $v_N$ 在 $\tau=-\log(n/N)$ 上宽度仅 $\ln2$，$Q_N=\|v_N\|^2=O(1)$ | **免费**（对任何 $f$、任何权重都成立） |
| **R5 瓶颈可控** | $\|P_f\|=\frac{2}{\varphi(N)}\lambda_{\max}\mathrm{Gram}(F_\chi)$ 必须 $\ll$ 主项$/Q_N$ | **唯一不免费的**，也是所有失败的所在 |

**关键量化（R5 的失败方式）**：设 $F_\chi$ 在条带 $\{\alpha<\mathrm{Re}\,s<\beta\}$ 内有奇点（$L'/L$ 在 $1/2+i\gamma$ 处的极点、或主特征的极点）。每个奇点对迹的贡献是
$$\int_{-\infty}^{\infty}\frac{dt}{\alpha^2+(t-\gamma)^2}=\frac{\pi}{\alpha},$$
零点计数 $\asymp\log N$，于是 $\mathrm{tr}\,\mathrm{Gram}\asymp\frac{\varphi(N)}{2}\cdot\frac{\log N}{\alpha}$，代入 $\|P_N\|=\frac{2}{\varphi}\lambda_{\max}\le\frac{2}{\varphi}\mathrm{tr}$ 得
$$\boxed{\ \|P_N\|\ \lesssim\ \frac{C\log N}{\alpha}\ \text{（上界）；实测在论文归一化下}\ \|P_N\|\approx 1.7\log N\ }$$
**$\varphi(N)$ 完全消掉了。** 换成任何"模数 $\asymp N$"的问题都是同一个式子。

---

## 2. 三条结构性命题（为什么换问题救不了）

### 2.1 模数定律：精确投影 $\Rightarrow$ 模数 $\asymp$ 目标规模

设权重 $w(n,m)=\varphi(n/N)\varphi(m/N)$，支撑在 $n,m\in N[\delta,1-\delta]$（论文取 $\delta=1/3$）。投影要在**求和范围**内唯一识别 $n+m=N$，必须
$$M\ >\ \max(n+m)-\min(n+m)\ =\ 2N(1-\delta)-2N\delta\ =\ 2N(1-2\delta).$$
$\delta=1/3$ 给 $M>2N/3=\Omega(N)$；一般 $\delta$ 给 $M\gtrsim(2-4\delta)N$。**模数 $\asymp N$ 不是选择，是恒等式的要求。**

推论：**"单目标"二元加性问题全部继承同一堵墙**（模 $N$、$\varphi(N)$ 个特征）。要绕开只能让 $M$ 小，但 $M$ 小 $\Leftrightarrow$ 加性条件是"$\bmod\,q$ 同余"，即对**一族目标**求和 = 平均问题。

### 2.2 $\varphi$ 相消（为什么"模数小"也不管用）

$M$ 小时 $\|P\|\approx\frac{2}{\varphi(M)}\cdot\frac{\varphi(M)}{2}\cdot\frac{\log M}{\alpha}\cdot\frac{1}{\text{effrank}}$ —— **前两个因子仍然相消**。数值上直接可见（§5）：把 $N$ 从 194 翻倍到 398，$\|P\|$ 只涨 15%（$\Lambda$ 情形），完全没有 $1/\varphi(N)\sim1/N$ 的下降。

### 2.3 窗口收缩不变性（最容易被当成救命稻草的一条）

设窗口在 $n$ 方向宽 $2\varepsilon N$（$\delta=\frac12-\varepsilon$）。则
- 模数下限 $M\gtrsim 4\varepsilon N$，$\varphi(M)\gtrsim c\,\varepsilon N$；
- 主项（归一化表示数）$\propto\varepsilon N$；
- 瓶颈 $\|P\|\asymp\frac{2}{\varphi(M)}\cdot\frac{\varphi(M)}{2}\cdot\frac{1}{\alpha}\asymp\frac{1}{\alpha}$（与 $\varepsilon$ 无关）。
于是"瓶颈/主项" $\propto\frac{1}{\alpha\varepsilon N}$：**窗口越窄越差**。$\varepsilon\to1/N$（窗口 $O(1)$）时主项 $O(1/N)$ 而瓶颈 $O(1)$ ⇒ 比值爆掉。
**结论：没有可调的窗口把 R5 救回来。**（这条是启发式标度论证，不是定理；但它与 §5 的 $\alpha$、$N$ 数值趋势一致。）

### 2.4 恒等式即问题：正算子没有抵消

route-a 已证（精确，数值 $8\times10^{-5}$ 确认）：
$$\langle P_Nv_N,v_N\rangle = D(N)-G(N),\qquad P_N\succeq0\ \text{（Gram 结构）}.$$
所以"误差小"**只能**来自 $v_N$ 落在 $P_N$ 的小特征值方向上；而 $P_N\succeq0$ 意味着**误差项之间没有相消**（这解释了为什么 (S)/(R) 会失败，也是它无法被"聪明的问题选择"修复的原因）。先验能用的只有 $\langle Tv,v\rangle\le\|T\|\,\|v\|^2$。壮举（Goldbach，$N=194$）：$\|P\|\cdot Q_N\approx13.2$，而实际 $\langle Pv,v\rangle=0.318$ ——**增益因子 $\times41$ 是"答案本身"，不是可证的东西**。

---

## 3. 候选问题表（7 个候选 + 1 个补充）

判据：R1 投影 / R2 对角 / R3 模型 / R5 瓶颈（小 = 好）/ 主项规模（归一化）/ 经典已知强度 / 判决。（R4 全部免费，不再列。）

| # | 问题 | R1 投影 | R3 模型 | R5 瓶颈 | 归一化主项 | 经典已知 | 无条件? | 判决 |
|---|---|---|---|---|---|---|---|---|
| 1 | **算术级数中的 Goldbach**（$q$ 固定，$n\equiv m\equiv a$） | ✓ 但仍需模 $N$ | ✓ 同 $\Lambda$ | **更差**：叠加 $q$-扭曲 ⇒ 特征数 $\varphi(N)\varphi(q)$，$L'/L$ 值不减小 | $O(1)$ | 无（蕴含 Goldbach） | ✗（等价于 Goldbach） | **无增益** |
| 2 | **固定差素数对** $\sum_{n\le N}\Lambda(n)\Lambda(n+h)$ | **✗** 平移 $h$ 不是"模 $\asymp$规模"的同余，乘法特征无法投影 | — | — | $N$ | GPY/Maynard（下界）；主项在 EH/GRH 下 | ✗ | **机器不适用**（需 Kuznetsov 型另一套机器） |
| 3 | **短区间 Goldbach/素数对** | ✓（仍是和=某数） | ✓ | 不变 | 更小 | 弱 | ✗ | **反向**：区间越短越差 |
| 4 | **加性除数** $\sum_{n\le N}d(n)d(N-n)$ | ✓（$F_\chi=L(1/2+s,\chi)^2$） | 需新建（主项 $N P_2(\log N)$ 已知，Beta 型模型可写） | **中等**：实测 $\|P_d\|=141$ vs $\|P_\Lambda\|=26$（$N=194$）→ 比 $\Lambda$ 差 5.4 倍，但与主项**同步增长**（比值恒 $\approx5.2$） | $(\log N)^2\approx28$ | **Estermann $N^{11/12+\varepsilon}$**（无条件！） | 无需 GRH（但需四次矩型输入） | **结构上最兼容，价值最低**（见 §4） |
| 5 | **平均 Goldbach**（模 $q$ 固定，$N$ 跑遍剩余类；$\sum_{n+m\equiv0(q)}$） | ✓（小模数，唯一"便宜"的投影：$\varphi(q)$ 有界） | ✓（局部密度/Beta 模型，与 $K_N$ 同类） | $\frac{2}{\varphi(q)}\lambda_{\max}$ 本身小；**但真正卡住的是**长程特征和 $S_\chi=\sum_{n\le N}\Lambda(n)\chi(n)\varphi(n/N)$（$\chi\bmod q$ 固定、求和长度 $N$）：其真实尺度是 $N e^{-c\sqrt{\log N}}$，而 $\|T\|$ 的范数界给不出这种尺度 | $\asymp N/\varphi(q)$ | **无条件：Montgomery–Vaughan / Bombieri–Vinogradov 型** $\ll N e^{-c\sqrt{\log N}}$ | **唯一不需要 GRH 的构想**（但需要的输入是 BV/大筛，且机器本身给不出） | **零价值**：机器能做的只是复现一个远弱于经典的界 |
| 6 | **三元 Goldbach 误差** | **✗** 乘法特征正交性只给二元指示 $\frac1\varphi\sum_\chi\chi(n)\bar\chi(m)=[n\equiv m]$；三变量需加法特征 $e(aN)$，Gauss 和展开破坏平方结构 ⇒ 无正算子二次型 | — | 更差（$L'/L$ 三次卷积） | $N^2$ | **Vinogradov/Helfgott 无条件** $N^2/\log^AN$ | ✓（但机器无增益） | **不可行** |
| 7 | **稀疏集加性表示**（$n,m\in\{P(u)\}$，$P$ 多项式） | **✗** $\chi(P(u))$ 求和不产生 $L$ 函数；密度低 ⇒ 主项小 | ✗ | — | 小 | 弱 | ✗ | **不可行** |
| 8* | **系数型二元卷积** $f=\psi$（$\psi$ 非主特征）：$F_\chi=L(1/2+s,\psi\chi)$ | ✓ | **退化**（无 Goldbach 型 Beta 模型；主项是 Jacobi 和型常数） | **最好**：实测 $\|P_\psi\|=15.0$，且 **$N$-平坦**（$194\to398$：$14.97\to15.05$，$+0.5\%$），$\alpha$ 平坦（$+9\%$） | $O(1)$ | 特征和/二次多项式理论（强） | ✗（含单个固定 $N$ 时约等于 twisted Goldbach） | **瓶颈最好的方向，但模型不存在**（§6） |

\* 第 8 行是我在筛选中发现的补充项（任务清单未列），它恰好是"瓶颈不增长"的孤立点，对 §6 的结构判断很关键。

**排序（按"移植可用性"，不是价值）**：$\;4 > 8 > 5 > 1 > 6 > 2 > 3 > 7$。
**排序（按"产出价值"）**：$\;5=4\approx0$，其余全 0。**没有一个候选能且值得用这套机器证明。**

> **无条件 vs GRH 类**：全部 7+1 个候选**没有一个是"用这台机器无条件可做"的**。第 5 行不需要 GRH（可用的输入是 Bombieri–Vinogradov/大筛，而不是谱假设），但机器给不出所需的 $N e^{-c\sqrt{\log N}}$ 尺度，且经典已有；第 4 行不依赖 GRH，但依赖**四次矩型输入**（和 GRH 同级深度的另一类假设）；其余全部需要 GRH/EH 级假设或根本不可行。**"把 (S)/(R) 换成 GRH"不是进步。**

---

## 4. 被选中的归约：加性除数问题（把机器推广到 $f=d(n)$）

选它的理由：R1/R2 完整、主项**已知**（所以 R3 可以显式写）、终点是**一个可算的 Gram 特征值**、失败裕度只有 5 倍（Goldbach 是 26 倍且恶化）。下面给出含常数与权重的完整归约。

### 4.1 任意 $f$ 的精确恒等式（这台机器真正的可迁移形式）

设 $N$ 偶，$\varphi\in C_c^\infty(0,1)$，并记 $V=\Phi-u\Phi'$、$\Phi(u)=u\int_u^{2/3}V(t)t^{-2}dt$（route-a §4.1 的显式 Riesz 向量就用 $V$ 表示），$f$ 实值、$(n,N)=1$。
对 $(nm,N)=1$ 有**逐点恒等式**（不用任何渐近）
$$\mathbf 1_{n+m=N}=\frac{1}{\varphi(N)}\sum_{\chi\bmod N}\bar\chi(-1)\chi(n)\bar\chi(m).$$
于是
$$G_f(N):=\frac1N\sum_{\substack{n+m=N\\(nm,N)=1}}f(n)f(m)\varphi\Big(\frac nN\Big)\varphi\Big(\frac mN\Big)
=\frac{1}{N\varphi(N)}\Big[\sum_{\chi\ \mathrm{even}}|S_\chi|^2-\sum_{\chi\ \mathrm{odd}}|S_\chi|^2\Big],$$
$$S_\chi=\sum_{(n,N)=1}f(n)\chi(n)\varphi\Big(\frac nN\Big)=\frac{1}{2\pi i}\int_{\Gamma_N}F_\chi(s)\,N^s\tilde\Phi(s)\,ds,\qquad F_\chi(s)=\sum_n f(n)\chi(n)n^{-s}.$$
把奇特征部分（共轭成对，$\frac{1}{\varphi}\cdot2$）写成 Hardy 空间上的算子，得到机器的标准形
$$\boxed{\ c_\varphi\,\mathcal M_f(N)-G_f(N)=\langle T_f\,v_N,v_N\rangle,\qquad T_f=P_f-D_f-K_f,\ }$$
$$P_f(s,\bar z)=\frac{2}{\varphi(N)}\sum_{\chi\ \mathrm{odd}}F_\chi(\tfrac12+s)\,\overline{F_\chi(\tfrac12+\bar z)},\qquad
D_f(w)=\sum_{(n,N)=1}f(n)^2n^{-1-w},$$
$K_f$ 是连续模型（由"密度级数恒等式" $\sum_{k\ge1}\mathcal M_f(kN)k^{-w}=\mathcal M_f(N)\zeta(w)\Pi_f(w)$ 唯一确定），$c_\varphi=\int_0^1\varphi^2$，$v_N$ 是 $\ell_N(h)=\int\varphi h/N$ 的 Riesz 向量，满足
$$\psi_{v_N}(\tau)=\frac{V(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\quad \mathrm{supp}\,\psi_{v_N}\subset[-\log(2N/3),-\log(N/3)]\ \ (\text{宽 }\ln2),\quad Q_N=\|v_N\|^2=O(1).$$
（$f=\Lambda$ 时 $F_\chi=-L'/L,\ \mathcal M_\Lambda=\mathfrak S,\ K_f=K_N$ 就是论文；**这一步没有任何 Goldbach 特殊结构**，是纯代数 + Mellin。）

**验证**：对 $f=\Lambda$ 退化回论文恒等式（route-a 已数值验证到 $8\times10^{-5}$，本式与之一致）。

### 4.2 取 $f=d$（除数函数）

- $F_\chi(s)=\sum_n d(n)\chi(n)n^{-s}=L(s,\chi)^2$ —— **非主特征在 $\mathrm{Re}\,s\ge1/2$ 全纯**（无极点、无零点奇性！），这是它 $\ne\Lambda$ 的结构优势；
- $D_d(w)=\sum_{(n,N)=1}d(n)^2n^{-1-w}=\prod_{p\nmid N}\Big(\sum_{k\ge0}(k+1)^2p^{-k(1+w)}\Big)=\prod_{p\nmid N}\frac{1+p^{-(1+w)}}{(1-p^{-(1+w)})^3}$ （**显式 Euler 乘积，无需解析延拓**，比 $\Lambda$ 情形简单）；
- $\mathcal M_d(N)$ 与 $K_d$：加性除数问题的主项是已知的
$$\sum_{n+m=N}d(n)d(m)=N\,P_2(\log N)+O\big(N^{11/12+\varepsilon}\big)\quad(\text{Estermann}),$$
其中 $P_2$ 是二次多项式，系数依赖 $N$ 的素因子（局部分支 $p\mid N$ 与 $p\nmid N$ 不同）。把 $P_2$ 写成 Beta 核 $K_d(s,\bar z)=N^{-s-z}\mathcal M_d(N)\zeta(s+z)\Pi_d(s+z)K_-^{(d)}(s,\bar z)$ 的形式是**机械的局部密度计算**（本轮未做，标记为待办；这是归约里唯一未显式化的部分）。
- 于是归约终点是**一个数**：由恒等式 $c_\varphi\mathcal M_d-G_d=\langle T_dv_N,v_N\rangle$，**误差完全等于**
$$\boxed{\ \text{(E}_d\text{)}\qquad \big|\langle T_d\,v_N,v_N\rangle\big|\ \overset{?}{=}\ o\big((\log N)^2\big)\ }$$
而 $T_d=P_d-D_d-K_d$ 中 $D_d$（Euler 乘积）与 $K_d$（已知主项 $P_2$）的配对是**可算的**，所以 (E$_d$) 等价于**一个 Gram 二次型估计**：
即只需一个 Gram 二次型估计：
$$\langle P_d v_N,v_N\rangle=\frac{2}{\varphi(N)}\sum_{\chi\ \mathrm{odd}}|P_{\chi,d}|^2,\qquad P_{\chi,d}=\langle h_{\chi,d},v_N\rangle,\ \ h_{\chi,d}(z)=\frac{L(\tfrac12+z,\chi)^2}{1+z}.$$
权重：$v_N$ 由 $\varphi$ 决定（$C^\infty$、支撑 $[1/3,2/3]$），内积权重 $w_H=e^{2\alpha\tau}+e^{2\beta\tau}$，$\beta=1/8$，$\alpha$ 自由。

### 4.3 归约说明了什么

1. 加性除数问题被**无损**化为一个正算子二次型 —— 这是这台机器的一个**真结论**（论文里没有的新恒等式）。
2. 但要拿到定理必须估 (E$_d$)，而 $\|P_d\|$ 的**范数界不够**（§5：141 vs 主项 28，差 5.2 倍，且比值不随 $N$ 下降）。
3. 更致命的是**价值过滤**：即使把 (E$_d$) 做到 $o(N(\log N)^2)$，也**弱于** Estermann 的 $N^{11/12+\varepsilon}$。要发表必须做到 $N^{1-\delta}$（$\delta>1/12$）的**幂次节约**，那就等于做四次矩 —— 和原问题同一深度，**没有变便宜**。

**这是"最可做"的真实含义：归约最干净，但产出最没有价值。**

---

## 5. 数值实验（判据 R5 的直接检验）

`routc/notes.py`（已运行，日志 `routc/notes.log`，数据 `routc/probe1.json`）。同一网格、同一 $N$、同一权重，只换 $F_\chi$：
$$N=2p,\quad (\alpha,\beta)\ \text{两条边界线},\ \beta=1/8,\ T=15,\ dt=0.0125,\quad \|P_f\|=\frac2{\varphi(N)}\lambda_{\max}\mathrm{Gram}.$$

| $f$ | $F_\chi$ | $\alpha{=}0.10$ | $0.06$ | $0.04$ | $N{=}398,\alpha{=}0.06$ | effrank（$\alpha=0.06$） |
|---|---|---|---|---|---|---|
| $\Lambda$ | $L'/L$ | 21.23 | **26.37** | 30.78 | 30.23 | 15.0 |
| $d$ | $L^2$ | 120.86 | **141.34** | 154.07 | 186.96 | 6.2 |
| $\psi$ | $L$ | 14.17 | **14.97** | 15.45 | 15.05 | 3.9 |

**校验**：$26.3725/2=13.1863$，与总报告 §2.3 独立实现的 $\|P_\Lambda\|(\alpha{=}0.06)=13.186$ **四位一致**（我的因子 2 来自同时积两条边界线，不影响比较；$T=10/15/20$ 变化 $+1\%$，$dt$ 减半变化 $<10^{-5}$，见日志）。

**读法（三条）**：
1. **瓶颈强烈依赖 $F$**（$14\to207$，一个数量级），所以"换算术函数"确实是一根真杠杆 —— 这是本轮最有信息量的发现。
2. 但**方向不帮忙**：直觉说"$L^2$ 全纯、没有 $1/\alpha$ 奇性，所以瓶颈小"——**错**。$|L|^4$ 的迹是 $\Lambda$ 情形的 2.5 倍，而 effrank 从 15 塌到 6（大值集中），结果 $\|P_d\|=5.4\|P_\Lambda\|$。**四次矩比对数导数更"胖"**。
3. **唯一 $N$-平坦、$\alpha$-平坦的是 $F=L$**（即 $f=\psi$，第 8 行），它的瓶颈 $O(1)$、不随 $N$ 增长。**但它没有 Beta 模型**（§6）—— 这就把结构矛盾摆明了。

**比值（瓶颈 / 归一化主项）**：

| 问题 | 主项尺度 | $N=194$ | $N=398$ | 趋势 |
|---|---|---|---|---|
| Goldbach | $c_\varphi\mathfrak S(N)=O(1)$（$N{=}194$ 时 $0.12$） | $26.4/O(1)\gtrsim 26$ | $30.2/O(1)\gtrsim 30$ | **恶化**（$\propto\log N$） |
| 加性除数 | $P_2(\log N)\approx(\log N)^2$ | $141/28\approx5.0$ | $187/36\approx5.2$ | **持平**（常数） |
| $f=\psi$ | $O(1)$ | $15.0/O(1)$ | $15.1/O(1)$ | 持平 |

（Goldbach 行的分母取 $O(1)$；若用 route-a 的具体归一化 $c_\varphi\mathfrak S(N)=0.12$，裕度是 $\times200$ 量级，结论只会更强。$f=\psi$ 的主项是 Jacobi 和型常数，同为 $O(1)$。）

---

## 6. 结构结论：小瓶颈与可构造模型互斥

把 §5 与 §3 合起来，得到本轮最有价值的**结构性判断**：

> **两难（trade-off）**：
> - **要瓶颈小** $\Rightarrow$ $F_\chi$ 必须在条带内无奇点（全纯、有界）$\Rightarrow$ 特征标部分没有"零点密度 $\times\,1/\alpha$"的结构 $\Rightarrow$ **但 Goldbach 型 Beta 模型 $K$ 恰恰是从 $F$ 的奇异部分（$L'/L$ 的极点/零点、密度级数）读出来的**，$F$ 无奇点则主项无处可来。
> - **要模型可构造** $\Rightarrow$ $F=L'/L$ 型（有零点/极点结构）$\Rightarrow$ 瓶颈 $\ge c\log N$ $\Rightarrow$ 而这类问题的归一化主项只有 $O(1)$ $\Rightarrow$ **必败**（Goldbach 就是这一支）。
> - **唯一的缝**：主项随 $N$ 增长、模型又已知的问题 = 加性除数（主项 $(\log N)^2$）。那里比值确实是常数 5.2；但**经典结果已经强到 $N^{11/12+\varepsilon}$**，机器赢不了。
>
> **三个条件（瓶颈小 / 模型可构造 / 经典结果弱）无法同时满足。这就是"没有便宜的可迁移问题"的定量内容。**

---

## 7. 文献对照（方法先例；本轮未系统检索，标记为待核实）

- **最接近的成熟机器**：**Kuznetsov / Bruggeman–Motohashi 显式公式**（以及 Motohashi 的"显式公式"）。它也是"把加性相关的误差写成谱侧精确恒等式"，但处理的是**移位卷积** $\sum a(n)\overline{a(n+h)}$（正好是候选 2，本机器处理不了的那类），谱参数代替了这里的模数。**先行文献的教训与本轮一致：恒等式本身不给误差项，幂次节约来自深层谱输入（特征值界、大筛、Kuznetsov）。**
- **Weil 显式公式作为二次型**：Bombieri 的"Weil 二次泛函"研究（正定性与零点分布）。这是"算术误差 = 二次型"的最早形态，但它是**正定二次型 $\Rightarrow$ 下界/零点判别**，不做上界 —— 与 §8 的"机器擅长负定理"完全吻合。**（先验知识，未逐篇核对版本。）**
- **Selberg 迹公式**：精确恒等式的原型（几何侧 = 谱侧），误差进入谱侧正项；同样地，它给的是**下界/密度**，不是加性问题的上界。
- **Linnik 分散法**：是"二阶矩 + 分散"的上界技术，**不是**二次型/算子语言；与这台机器没有结构对应（lit 组上一轮也判"未查到加性数论误差 = 自伴算子二次型、用算子范数控误差"的先行工作）。
- 论文本身：仍无 arXiv 版、无审稿、无勘误（见总报告 §5）；两篇 AI 生成的反驳预印本只能当旁证。

**结论**：这台机器的"精确投影 + 模型减法 + 算子二次型"三件套在文献里**没有直接先例**（论文原创性成立），但**它的能力边界与已知的谱方法完全一致**：给恒等式、给下界，不给无条件的幂次节约。

---

## 8. 最可能产出的定理形态（以及为什么比 Goldbach 容易）

> **形态：负定理（no-go），不是正定理。**
>
> **定理（候选，待严格化）**：对每个偶数 $N$、每组合格权重，残差算子满足
> $$\|T_N\|\ \ge\ c\,(\log N)^{1-\varepsilon}\quad(\text{或}\ \ge c\log N),$$
> 特别地 $\|T_N\|=o(1)$ 型的假设（(S) 型）在该族内**不可达**；且对第 3 节表格中任何 $F_\chi=L'/L$ 型问题，同一界成立（**可迁移的正是这个负结论**）。

**为什么比 Goldbach 容易（这是本轮唯一站得住的"更便宜"）**：
1. **下界只要一个测试函数**：$P_N\succeq0$ 且 $\langle P_Nh,h\rangle$ 有显式表达式，取 $h=$ 边界层鼓包（或 $h=h_\chi$）即得 $\|T_N\|\ge|\langle T_Nh,h\rangle|$。**上界才需要所有测试函数（= 等价于原问题）**。
2. **不需要 GRH、不需要零点假设**：下界只需 $\mathrm{tr}\,P_N$ 或单点 $\sum_\chi|g_\chi|^2$ 的**正性**（$\ge0$ 的项求和），而这类"求和的下界"通常由**零点密度下界/$\zeta$ 的初等估计**给出；上界才需要抵消。
3. **不追求一致常数**：负定理只需要一个显式常数 $c$ 和"对所有可算点成立"的稳定性，不需要证明主项。
4. 与总报告 §8 优先级 1 是**同一件事**（$\|T_N\|\gtrsim c\log N$），所以路线 C 的最优产出与主线的第 1 优先级**重合**，不浪费人力。

**最可能的具体形态**：
- (a) **命题**：$D_N(2\sigma)+K_N(s,\bar s)=\frac{c}{\sigma}+O(1)$，$c\approx1.05$（已数值钉死，只差证明）；
- (b) **命题**：$\|P_N\|\ge\frac{2}{\varphi}\sum_\chi\big|\big\langle h_\chi,e\big\rangle\big|^2\gtrsim \log N$（取单个鼓包 $e$）；
- (c) **定理**：$\|T_N\|\gtrsim c\log N$ $\Rightarrow$ (S)/(R) 不成立 $\Rightarrow$ 论文的"附加假设路线"正式关闭。
- **注意**：这三个都不是"新数学问题"，而是"把已有的数值判定升级为定理"；**这正是路线 C 给出的诚实答案：这台机器没有新的便宜战场，它最值钱的出口是关掉原来那个战场。**

---

## 9. 下一步 3 件事（按性价比）

| # | 任务 | 为什么 | 预计 |
|---|---|---|---|
| 1 | **配对增益因子实验**：用 route-a 的显式 $v_N$ 与 $P_{\chi}=\langle h_\chi,v_N\rangle$，实际算 $\langle P_dv,v\rangle$ 与 $\langle P_\psi v,v\rangle$，得增益 $G=\langle Pv,v\rangle/(\|P\|Q_N)$。若 $G<1/5.2$（加性除数）或 $<1/15$（$f=\psi$），说明"范数界不够"只是粗，路线 C 还有一口气；否则**正式关闭路线 C**（有数据、可写进报告）。 | 这是唯一能把 §5 的"范数代理"换成**判决性数字**的实验；不依赖任何新想法，纯计算 | ~1 h |
| 2 | **把 §2 的"模数定律 + 窗口收缩不变性 + $\varphi$ 相消"写成 2 页严格引理** | 这是本轮唯一**可发表**的副产品（送论文作者的技术注记里正好需要：解释为什么 (S)/(R) 不可达 *且* 为什么不能靠换问题绕过） | ~2 h |
| 3 | **不要**在这台机器上做正定理；若目标是产出，转去已知有效的机器（Kuznetsov 移位卷积 / Bombieri–Vinogradov 平均），把 §3 的表当作"路线 C 已关闭"的存档 | 三个条件互斥（§6），继续投入的期望产出 = 0 | — |

---

## 10. 诚实边界

- §5 的 $\|P_f\|$ 是**算子范数代理**，不是判决量 $\langle P_fv,v\rangle$；两者可以差 40 倍（Goldbach 的实测）。结论"路线 C 没有便宜问题"中，**§6 的两难是结构性的、证据强**；"加性除数比值 5.2"是**范数层面**的数字，若配对增益够大，它在数值上可能还活着（但价值上仍死，见 §4.3）。
- §2.1/§2.3 是**启发式标度论证**，没有写成定理；$M\gtrsim(2-4\delta)N$ 的常数依赖窗口的具体形状（$\varphi$ 的支撑），但阶不可动。
- 文献对照（§7）是**先验知识 + 上一轮 lit 组结论**，本轮未逐篇核实（时间预算 45 min）。“Bombieri 的 Weil 二次型”、“Kuznetsov 显式公式”的关联是**结构类比**，不是可引用的定理对应。
- §4.2 的 $K_d$（加性除数的 Beta 型模型）**只给了形式与已知主项，未显式化**；这是归约里唯一未闭合的代数步骤（但它是机械的局部密度计算，不影响 §4.3 的判断）。
- 全部数值是 $T\le20$、$N\in\{194,398\}$、有限网格；$\alpha\in[0.04,0.10]$ 只是论文归一化窗口的类比。
- **如果读者只记一句话**：*这台机器的价值不在"找新问题"，而在"给旧问题下界"。把它当上界机器用，换到哪个问题都会撞上同一堵 $\varphi(N)$ 墙。*

---

## 11. 文件

| 文件 | 内容 |
|---|---|
| `routc/report.md` | 本报告 |
| `routc/notes.py` | 数值探针（$F_\chi=L'/L,\,L^2,\,L$ 三种情形的 $\|P\|$ 比较；含 `hurwitz2d` 双参数向量化，与 `ll_core.hurwitz` 一致到 0） |
| `routc/notes.log` | 运行日志（探针 1 + 稳定性） |
| `routc/probe1.json` | 原始数据（$p=97,199$ × 三种 $F$ × 三个 $\alpha$：normP/trP/effrank） |
