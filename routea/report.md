# 路线 A 报告：Li–Liu 泛函的**显式 Riesz 向量**，与二次型恒等式 $c_\varphi\mathfrak S(N)-G(N)=\langle T_Nv_N,v_N\rangle$ 的数值检验

**日期**：2026-11-24  **负责人**：route-a（task-1，**最终版**）
**目录**：`routea/`   **只读依赖**：根目录 `ll_core.py`（未修改）

---

## 0. 结论先行（严格分级）

| 级别 | 内容 |
|---|---|
| **已验证（解析 + 数值）** | **Riesz 向量 $v_N$ 有完全显式表达式**，不需要任何有限维逼近：$$\psi_{v_N}(\tau)=\frac{V(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad V(u)=\Phi(u)-u\Phi'(u),\quad w_{H,N}(\tau)=e^{2\alpha\tau}+e^{2\beta\tau},$$ 支撑在 $\tau\in[-\log(2N/3),-\log(N/3)]$（宽度 $\ln 2$）。数值验证 Riesz 性质 $\ell_N(h)=\langle h,v_N\rangle$ 相对误差 $\mathbf{1.1\times10^{-12}}$。 |
| **已验证（数值）** | $Q_N=\|v_N\|^2=\frac1{2\pi}\int |V(e^{-\tau}/N)|^2/w_{H,N}\,d\tau$，$N=194$ 时 $Q_N=0.753/0.852/0.956/1.064$（$\alpha=0.04/0.06/0.08/0.10$）⇒ **论文"$Q_N\ll_\varphi 1$"成立（量级 $O(1)$）**。 |
| **已验证（数值，1e-13）** | 论文的投影恒等式 (2.2) $G(N)=D(N)-P(N)$：用我们的 $\varphi=\sin^4(3\pi u)$ 独立暴力计算，$D-P=0.003629887475$ vs $G=0.003629887476$，差 $\mathbf{7.6\times10^{-13}}$。 |
| **已验证（解析）** | **二次型的 $P$ 部分就是算术投影**：对 $h_\chi=g_\chi/(1+s)\in H^2$ 用 Riesz 性质得 $\int_\Gamma\frac{g_\chi(s)}{1+s}\overline{v_N(s)}|ds|=-P_\chi$，故 $\langle P_Nv_N,v_N\rangle=P(N)=\frac2{\phi(N)}\sum_\chi|P_\chi|^2$ 精确成立。⇒ 恒等式 $\langle T_Nv_N,v_N\rangle=c_\varphi\mathfrak S-G$ **等价于** $$\langle D_Nv_N,v_N\rangle+\langle K_Nv_N,v_N\rangle=D(N)-c_\varphi\mathfrak S(N)=0.2002791\ldots$$ 于是数值难点只剩 $D$、$K$ 两项。 |
| **数值证据（未收敛）** | $\langle D_Nv_N,v_N\rangle+\langle K_Nv_N,v_N\rangle$ 的边界双积分实现完成、逐项校验通过；$T=10$ 给 $0.19905$（与 $0.20028$ 差 $0.6\%$），但 $T=14$ 给 $0.1458$、$T=20$ 直接数值爆掉（$-1.96\times10^8$，见 §3.4）。⇒ **不能宣称验证了定理 7.1**；但 $T=10$ 的 $0.6\%$ 吻合是"数值证据"级别的正面信号。 |
| **推测** | 慢收敛/失稳是**数值方法**的问题（$v_N$ 在边界上只按幂律衰减 + $K$ 核在"反角" $|K_N|\sim|A(w)|/(|t||u|)$ 不指数衰减 + $\Gamma(1-w)^{-1}$ 的指数放大），不是恒等式本身的问题；恒等式在解析上已被我们独立复核（§3.1 的重推，且退化到 $P(N)$ 精确值）。 |

### 任务书里的"核心难点"实际上不是难点
任务描述认为难点是"把 $H^2(S_\alpha)$ 离散化 + 求出 Riesz 向量"。**事实是：论文 Lemma 5.2 的 Fourier–Laplace 表示已经给出了 $H^2(S)$ 与 $L^2(\mathbb R,w_H(\tau)d\tau)$ 的等距同构，Gram 矩阵是对角的**，所以：
- 不存在"需要离散化才能求 Gram 矩阵"的问题；
- Riesz 向量由 Mellin 反演一步算出，是**初等显式函数**；
- 这正是论文 Prop 7.4 自己做的事（$V(u)=\Phi(u)-u\Phi'(u)$ 就出现在论文 (7.15)），我们独立重推并做了数值核对。

---

## 1. 显式 Riesz 向量（任务 1+2 的完整解）

### 1.1 空间
论文 (2.14)(2.16) 与 Lemma 5.2：条带 $S=\{\alpha<\Re s<\beta\}$，
$$\mathcal H=H^2(S)=\Big\{h \text{ holomorphic}:\ \|h\|^2=\sup_{0<\varepsilon}\int_{\mathbb R}\big(|h(\alpha+\varepsilon+it)|^2+|h(\beta-\varepsilon+it)|^2\big)dt<\infty\Big\},$$
内积 $\langle h,g\rangle=\int_{\Gamma}h(s)\overline{g(s)}\,|ds|$（对第一个变量线性，$\Gamma=(\alpha+i\mathbb R)\cup(\beta+i\mathbb R)$）。等距同构
$$(U_H\psi)(s)=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)e^{s\tau}d\tau,\qquad \|\psi\|^2_{L^2(\mathbb R,w_H d\tau)}=\|U_H\psi\|^2_{\mathcal H},\quad w_H(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}.$$
**这个 $\psi$ 就是"离散化坐标"**：取任意一组 $\tau$ 上的求积节点/基即可，Gram 矩阵是对角权重 $w_H(\tau_k)\Delta\tau_k$。

### 1.2 泛函
$$\ell_N(h)=\frac{1}{2\pi i}\int_{(\sigma)}N^s\widetilde\Phi(s)(1+s)h(s)\,ds,\qquad \alpha<\sigma\le \tfrac19,\quad \widetilde\Phi(s)=\int_0^\infty\Phi(u)u^{s-1}du,$$
$\Phi(u)=\sqrt u\,\varphi(u)$，$\varphi\in C_c^\infty$ 非负、关于 $1/2$ 对称、支撑在 $[1/3,2/3]$。

**关键恒等式**（分部积分）：令 $V(u)=\Phi(u)-u\Phi'(u)$，则 $\widetilde V(s)=(1+s)\widetilde\Phi(s)$。

对 $h=U_H\psi$：
$$\ell_N(U_H\psi)=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)\Big[\frac1{2\pi i}\int_{(\sigma)}\widetilde V(s)\,(Ne^{\tau})^s ds\Big]d\tau
=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}\psi(\tau)V(e^{-\tau}/N)\,d\tau,$$
最后一步是 Mellin 反演 $V(u)=\frac1{2\pi i}\int_{(\sigma)}\widetilde V(s)u^{-s}ds$（取 $u=e^{-\tau}/N$）。交换次序的合法性：$\widetilde V$ 在竖直线上可积（$\varphi\in C_c^\infty$）、$\psi$ 有紧支撑（论文 Prop 7.4 的论证）。

### 1.3 Riesz 向量
由 $\langle h,v\rangle=\int\psi_h(\tau)\overline{\psi_v(\tau)}\,w_H(\tau)d\tau$ 与上式比较得
$$\boxed{\ \psi_{v_N}(\tau)=\frac{V(e^{-\tau}/N)}{\sqrt{2\pi}\,w_{H,N}(\tau)},\qquad \mathrm{supp}\,\psi_{v_N}=[-\log\tfrac{2N}{3},-\log\tfrac{N}{3}]\ }$$
（$V$ 实 ⇒ $\psi_{v}$ 实。）等价地
$$v_N(s)=\frac{1}{\sqrt{2\pi}}\int_{\tau_1}^{\tau_2}\psi_{v_N}(\tau)e^{s\tau}d\tau,\qquad
Q_N=\|v_N\|^2=\frac{1}{2\pi}\int_{\mathbb R}\frac{|V(e^{-\tau}/N)|^2}{w_{H,N}(\tau)}d\tau,$$
与论文 (7.15) 一致（换元 $u=e^{-\tau}/N$ 即得论文的 $u$-积分形式）。

**意义**：$v_N$ 的"频率支撑"只在 $\tau\approx-\log N$（区间 $[-\log N-0.405,-\log N+\log 2-0.405]$，宽 $\ln2$）——这与路线 B 的结论（$\|T_N\|$ 由 $t$-方向高频方向驱动，二次型只占范数的极小部分）**方向一致**：$v_N$ 不是高频向量。

---

## 2. 数值验证 I：Riesz 性质 $\ell_N(h)=\langle h,v_N\rangle$

方法：取光滑测试密度 $\psi_h(\tau)=e^{-((\tau-\tau_0)/\sigma_0)^2}$，用**真正的二维复积分**计算
$\ell_N(h)=\frac1{2\pi}\int_{\mathbb R}N^{\sigma+it}\widetilde\Phi(\sigma+it)(1+\sigma+it)h(\sigma+it)dt$，其中 $h(\sigma+it)=\frac1{\sqrt{2\pi}}\int\psi_h(\tau')e^{(\sigma+it)\tau'}d\tau'$（与 $v_N$ 的显式公式**独立**）；
另一侧用 §1.3 的显式 $\psi_{v_N}$ 算 $\langle h,v_N\rangle=\int\psi_h\overline{\psi_v}w_Hd\tau$。

| $\varphi$ | $\ell_N(h)$ | $\langle h,v_N\rangle$ | 相对误差 |
|---|---|---|---|
| $\sin^4(3\pi u)$ | $-6.156251364443\times10^{-2}$ | $-6.156251364449\times10^{-2}$ | $1.07\times10^{-12}$ |
| plateau bump | $+2.477115583489\times10^{-2}$ | $+2.477115583491\times10^{-2}$ | $8.87\times10^{-13}$ |

（$N=194,\alpha=0.06,\beta=1/8,\sigma=0.08$；$t$-截断 $T=60$ 与 $T=80$ 给出相同 12 位；$\sigma=0.08$ 与其它内点值一致，验证了 $\ell_N$ 的围道无关性。）

**结论：已验证。** 这个检验同时验证了 (a) $V$ 的公式、(b) Mellin 反演一步、(c) 归一化因子 $\sqrt{2\pi}$、(d) 围道无关性。

### $Q_N$（论文 (7.15)/(7.16)）

| $\alpha$ | 0.04 | 0.06 | 0.08 | 0.10 |
|---|---|---|---|---|
| $Q_N=\|v_N\|^2$（$\varphi=\sin^4$，$N=194$） | 0.7534 | 0.8519 | 0.9558 | 1.0637 |

$\alpha$ 增大时 $Q_N\to\frac{e^2}{2\pi}\int|V|^2du/u$（论文 (7.16) 的极限），数值上单调趋近，符合预期。**结论：$Q_N=O(1)$，论文"$Q_N\ll1$ 一致于 $N$"在数值上成立。**
另：$\varphi=\sin^4$ 时 $Q_N$ 随 $\alpha$ 的振幅只有 $\sim40\%$，$\varphi$ 换成 plateau bump 时 $Q_N=0.882$（$\alpha=0.06$）——$\varphi$ 依赖性弱，符合论文"$Q_N=O_\varphi(1)$"。

---

## 3. 数值验证 II：$\langle T_Nv_N,v_N\rangle$ vs $c_\varphi\mathfrak S(N)-G(N)$

### 3.1 两个重要的解析结构（本次工作的额外收获）

**(a) 投影恒等式 (2.2) 独立验证。** 直接暴力算
$P(N)=\frac2{\phi(N)}\sum_\chi|P_\chi|^2$，$P_\chi=\frac1{\sqrt N}\sum_n\Lambda(n)\chi(n)\varphi(n/N)$，$D(N)=\frac1N\sum_{(n,N)=1}\Lambda^2(n)\varphi^2(n/N)$：
$$P=0.318257970634,\quad D=0.321887858109,\quad D-P=0.003629887475,\quad G_{\text{暴力}}=0.003629887476\ \Rightarrow\ \text{差 }7.6\times10^{-13}.$$
（实现细节坑：$n=97$ 时 $\chi(97)=0$，必须显式跳过，否则 $P(N)$ 错 $0.36$。）

**(b) $P$ 部分是算术投影（精确）。** 对 $h_\chi(s)=\dfrac{g_\chi(s)}{1+s}$（$g_\chi=L'/L(1/2+s,\chi)$ 在条带内全纯、增长 $\ll\log|t|$ ⇒ $h_\chi\in H^2$）用 Riesz 性质：
$$\ell_N(h_\chi)=\frac1{2\pi i}\int_{(\sigma)}N^s\widetilde\Phi(s)g_\chi(s)ds=-P_\chi,\qquad
\langle h_\chi,v_N\rangle=\int_\Gamma\frac{g_\chi(s)}{1+s}\overline{v_N(s)}|ds|=:b_\chi .$$
⇒ $b_\chi=-P_\chi$，从而
$$\boxed{\ \langle P_Nv_N,v_N\rangle=\frac2{\phi(N)}\sum_\chi|b_\chi|^2=\frac2{\phi(N)}\sum_\chi|P_\chi|^2=P(N)\ \text{精确}\ }$$
**意义**：$P$ 部分根本不需要数值积分（不需要处理 $g_\chi$ 在 $\Re s=0$ 零点处的尖峰）。结合 (2.2) $G=D-P$，定理 7.1 的恒等式**等价于**
$$\langle D_Nv_N,v_N\rangle+\langle K_Nv_N,v_N\rangle=D(N)-c_\varphi\mathfrak S(N)=\mathbf{0.200279102558}.$$
这把"二次型验证"化成了**一个数**的比较，且把最难缠的 $P$ 部分移除了。

### 3.2 算子实现与逐项校验
用 (2.17) 的双边界积分
$$\langle T_Nv,v\rangle=\sum_{x,y\in\{\alpha,\beta\}}\int\!\!\int\frac{E_N(s_i,\overline{z_j})}{(1+s_i)(1+\overline{z_j})}v(z_j)\overline{v(s_i)}\,du\,dt,\quad s_i=x+it_i,\ z_j=y+iu_j,$$
三项分别用结构优化（$N=194$，$\phi(N)=96$，48 个奇特征）：
- $P_N(s,\bar z)=\frac2{\phi(N)}\sum_\chi g_\chi(s)\overline{g_\chi(z)}$ 是 **Gram 核** ⇒ $\langle Pv,v\rangle=\frac2{\phi(N)}\sum_\chi\big|\int \frac{g_\chi(z)}{1+z}\overline{v(z)}|dz|\big|^2\ \ge 0$（秩 48）——§3.1(b) 表明它 $=P(N)$；
- $D_N(s+\bar z)$、$K_N(s,\bar z)=A(s+\bar z)K_-(s,\bar z)$ 只依赖 $w=s+\bar z=c+i(t_i-u_j)$ ⇒ **Hankel 结构**，用 FFT 互相关 $O(N_t\log N_t)$；
- $A(w)=N^{-w}\mathfrak S(N)\zeta(w)\mathrm{PN}(w)$；$K_-$ 拆成 3 个关于 $(s,\bar z)$ 可分离的项。

**逐项校验（都通过）**：
| 检验 | 结果 |
|---|---|
| Hankel/FFT vs 暴力矩阵双和（$D$ 部分，3 组 $(x,y)$） | 差 $<2\times10^{-17}$ |
| $K_N(s,\bar z)$ vs `ll_core.K_N_beta(s,\bar z,·)` | 相对差 $<3\times10^{-13}$ |
| $A(w)$ vs `ll_core` 的 $N^{-w}\mathfrak S\zeta \mathrm{PN}$ | 相对差 $<10^{-15}$ |
| 自写 $D_N$（Euler–Maclaurin 解析求导，比 `ll_core.D_N_grid` 快 ~30 倍） vs `ll_core.D_N_grid` | 绝对差 $<1.5\times10^{-8}$（对方尾部近似误差量级）；对 mpmath 的 $\zeta',\zeta''$ 校验到 $1e-11$ |

> 中途发现并修正了三个真实错误：(i) $P_N(s,\bar z)$ 的第二个因子是 $\overline{g_\chi(z)}$ 而非 $g_{\bar\chi}(z)$（差一个复共轭会破坏 Gram 正性/使 $P$ 部分变负）；(ii) $V(u)=\frac12\sqrt u\,\varphi-u^{3/2}\varphi'$ 的第一项曾误写成 $\frac{\varphi}{2\sqrt u}$；(iii) 投影恒等式里 $\chi(n)=0$ 的点（$n\equiv0\bmod p$）必须跳过。

### 3.3 结果（当前最优，全部诚实列出）

$\varphi=\sin^4(3\pi u)$：$c_\varphi=35/384=0.0911458333$，$G=3.6298875\times10^{-3}$，**目标 $c_\varphi\mathfrak S-G=0.1179788681$**；由 §3.1(b)，等价目标 $\langle D\rangle+\langle K\rangle=0.2002791026$。

| $\alpha$ | $T$ | $dt$ | $P$ | $D$ | $K$ | 总计 $\langle T_Nv,v\rangle$ | $\langle D\rangle+\langle K\rangle$ | 与 $0.200279$ 的差 |
|---|---|---|---|---|---|---|---|---|
| 0.06 | 8 | 0.040 | $+0.25985$ | $-0.25688$ | $+0.08253$ | $+0.08551$ | $0.17435$ | $-13\%$ |
| 0.06 | 10 | 0.020 | $+0.30278$ | $-0.28913$ | $+0.09008$ | $+0.10373$ | $\mathbf{0.19905}$ | $\mathbf{-0.6\%}$ |
| 0.06 | 10 | 0.010 | $+0.30254$ | $-0.28907$ | $+0.09011$ | $+0.10358$ | $0.19896$ | $-0.7\%$ |
| 0.06 | 14 | 0.020 | $+0.34427$ | $-0.31889$ | $+0.17309$ | $+0.19847$ | $0.14580$ | $-27\%$ |
| 0.06 | 20 | 0.020 | $+0.34415$ | $-0.31889$ | $-1.96\times10^{8}$ | 爆 | — | 数值失稳 |
| 0.06 | 30 | 0.020 | $+0.34466$ | $-0.32019$ | $-1.22\times10^{20}$ | 爆 | — | 数值失稳（$\Gamma(1-w)^{-1}$ 指数放大） |
| 0.04 | 10 | 0.010 | $+0.31929$ | $-0.28939$ | $+0.09009$ | $+0.11998$ | $0.19930$ | $-0.5\%$ |
| 0.08 | 10 | 0.020 | $+0.28955$ | $-0.28890$ | $+0.09013$ | $+0.09077$ | $0.19877$ | $-0.8\%$ |

（表中 $D$、$K$ 是"$\langle D\rangle=-D$、$\langle K\rangle=-K$"的存储符号；$\langle D\rangle+\langle K\rangle=-(D+K)$ 列的数值已换成正号。）

**读数（诚实）**：
1. **$dt$ 已收敛**（$0.10373\to0.10358$，$0.19905\to0.19896$）：$g_\chi$ 尖峰（宽度 $\alpha$）、$\Gamma$ 振荡都已分辨。
2. **$T$ 未收敛且数值失稳**：$T:10\to14$ 把 $\langle D\rangle+\langle K\rangle$ 从 $0.199$ 拉到 $0.146$；$T=20$ 时 $K$ 出现 $10^8$ 级灾难。⇒ 这个实现**不能**用于下结论。
3. 但 $T=10$ 时 $\langle D\rangle+\langle K\rangle=0.19905$ 与解析预测 $0.20028$ 相差仅 $0.6\%$，且 $\alpha=0.04/0.08$ 在 $T=10$ 也给出 $0.1993/0.1988$（三者一致到 $0.3\%$，真值应 $\alpha$-无关）——**这是正面信号（数值证据级别）**，但不足以称为验证。
4. $P$、$D$、$K$ 各自都是 $O(0.1$–$0.3)$，合计只有 $0.1$ 量级 ⇒ 二次型远小于各分项；与路线 B"$\|T_N\|$ 大而二次型小"的结论相容（但注意：$P$ 部分 $=P(N)$ 是精确的，不是小量；抵消发生在 $D+K$ 与 $P$ 之间，且 $D+K$ 本身是 $O(0.2)$）。

### 3.4 失稳与慢收敛的诊断（重要，供后续修复）
1. **$K$ 核在"反角"不衰减**：$K_-$ 的第三项 $\dfrac{\Gamma(\frac12-s)\Gamma(\frac12-\bar z)}{\Gamma(1-s-\bar z)}$ 在 $t>0,u<0$ 时模长 $\to$ 常数（三个 $\Gamma$ 的指数因子精确抵消），于是 $|K_N|\sim|A(w)|/(|t||u|)$，只按多项式衰减；二维"角落"积分 $\int\!\!\int_{|t|,|u|>T}$ 因此收敛极慢（$\sim(\int_T^\infty |v|dt/t)^2$）。
2. **$\Gamma(1-w)^{-1}$ 的指数放大**：$|\Gamma(1-w)|^{-1}\sim e^{\pi|t-u|/2}$，在 $T=20$ 时 $|t-u|$ 可达 $40$，$e^{20\pi}\approx10^{27}$；而另两个 $\Gamma$ 因子 $\sim e^{-\pi|t|/2},e^{-\pi|u|/2}$ 到 $10^{-27}$——**这是 $T=20$ 数值失稳的直接原因**（双精度下大数相消/乘积精度损失）。
3. **$v_N$ 只有幂律衰减**：$\varphi$ 越光滑，端点边界层越窄（$\tau$ 坐标下宽 $\sim0.03$），$v_N$ 的 Fourier 变换在 $t\lesssim30$ 内几乎不衰减（数值：$|v_N|\approx0.15,0.13,0.065,0.012,4\times10^{-4}$ at $t=10,20,30,60$）。$T$ 需 $\sim10^2$ 才能到 $10^{-3}$。

---

## 4. 诚实的边界与下一步（可直接执行）

**已完成**：任务 1、2 **完全解决**（显式 Riesz 向量 + $Q_N$）；额外验证了论文投影恒等式 (2.2) 到 $1e-13$；并证明了**二次型的 $P$ 部分精确等于算术投影 $P(N)$**，从而把定理 7.1 的验证归约为一个数：$\langle D\rangle+\langle K\rangle\overset{?}{=}D(N)-c_\varphi\mathfrak S=0.2002791$。任务 3 的算子实现与逐项校验完成；任务 4 的对比**只做到"$0.6\%$ 量级的数值证据"**，$T$-截断未受控；任务 5（P/D/K 分解）已给出。

**卡在哪（一句话）**：$K_N$ 的 $\Gamma(1-w)^{-1}$ 指数放大 + $v_N$ 的幂律衰减 ⇒ 双边界积分在 $T\gtrsim14$ 时既慢又不稳。**这是纯数值实现问题，不是恒等式问题。**

**下一步（按优先级）**：
1. **重写 $K$ 部分为数值稳定形式**：把三个 $\Gamma$ 因子用 `loggamma` 合并成指数（$\exp[\log\Gamma(\frac12-s)+\log\Gamma(\frac12-\bar z)-\log\Gamma(1-s-\bar z)]$，或对 $\Gamma(1-w)^{-1}$ 用反射公式写成 $\Gamma(w)\sin(\pi w)/\pi$ 后再计算），彻底消掉 $10^{\pm27}$ 的中间量；同时用 $K$ 核的可分离性把"反角"的大贡献先解析积出（或做变量替换 $w=s+\bar z$）。
2. **换 $\varphi$ 使 $v_N$ 的 $t$-衰减最快**：不要"先给 $\varphi$ 再算 $V$"，而**直接给 $V$**（光滑、紧支撑、端点过渡宽度大），再由 $V=\Phi-u\Phi'$ 反解 $\Phi(u)=u\int_u^{2/3}V(t)t^{-2}dt$，$\varphi=\Phi/\sqrt u$。$\psi_v$ 的端点光滑性可精确控制 ⇒ $v_N$ 快衰减 ⇒ $T\approx20$ 足够。
3. **换验证表述**：用 $\langle T_Nv,v\rangle=\ell_N(T_Nv)$ 的**内点**表示
$\ell_N(T_Nv)=\frac1{2\pi i}\int_{(\sigma)}N^s\widetilde\Phi(s)\big[\int_\Gamma\frac{E_N(s,\bar z)}{1+\bar z}v(z)|dz|\big]ds$，
把 $t$-截断交给 $\widetilde\Phi$ 的快速衰减（$\varphi\in C_c^\infty$ ⇒ $|\widetilde\Phi(\sigma+it)|\lesssim(1+|t|)^{-6}$），只剩 $z$-方向 $v$ 的幂律衰减（$\int|v|dt/|t|$ 收敛更快）。
4. **便宜回归测试**：$N=2\cdot7=14$（$\#\chi=3$）把大 $T$ 测试跑在便宜情形上；或把 $T_N$ 换成光滑截断 $\chi T_N\chi$ 验证截断恒等式并显式控制误差。
5. **给论文作者的意见**：论文归一化 $\alpha_N=1/\log N$ 在 $N<e^8$ 时使条带退化（$\alpha_N>1/9$），所以"论文归一化下的数值验证"在小 $N$ 上不可能，只能用固定 $\alpha$ 做结构性验证——这与论文 "$N>e^{10}$" 的限制一致，但值得明确指出。

---

## 5. 文件与复现

| 文件 | 内容 |
|---|---|
| `routea/riesz.py` | $\varphi$ 族、$\Phi$、$V$、显式 $\psi_{v_N}$、$v_N(s)$、$Q_N$、$c_\varphi$、$G(N)$、$\mathfrak S(N)$ |
| `routea/fastzeta.py` | 向量化 $\zeta,\zeta',\zeta''$（Euler–Maclaurin 解析求导 + 复 digamma/trigamma）、$(\log\zeta)''$、$D_N$（比 `ll_core` 快 ~30×，精度 $1e-11$） |
| `routea/toperator.py` | $T_N$ 的边界双积分（P/D/K 分解 + Hankel/FFT） |
| `routea/test_riesz.py` | Riesz 性质（$1e-12$）、$Q_N$、算术侧验证 |
| `routea/scan_alpha.py` | $\alpha/T/N_t$ 扫描（结果 `routea/scan_alpha.json`） |
| `routea/_proj2.py` | 精确投影 $P(N),D(N)$ 与 (2.2) 的 $1e-13$ 验证 |
| `routea/_tconv.py` | $T$-收敛序列（§3.3 数据来源；含 $T=20$ 失稳的复现） |

复现：
~~~bash
./.venv/bin/python ll_core.py                 # 共享核心自检 ALL PASS
./.venv/bin/python routea/test_riesz.py       # Riesz 性质 1e-12 + Q_N + 算术侧
./.venv/bin/python routea/_proj2.py           # 精确投影恒等式 (2.2) 验证 1e-13
./.venv/bin/python routea/scan_alpha.py       # alpha/T/Nt 扫描（约 4 分钟）
./.venv/bin/python routea/_tconv.py           # T-收敛序列（约 5 分钟，含 T=20 失稳）
~~~

---

## 6. 一句话总结

**路线 A 的"Riesz 向量"部分意外地是完全解析的**（$v_N$ 是初等显式函数，$H^2$ 的 Gram 矩阵对角），论文 Prop 7.4 的 $Q_N\ll1$ 已数值确认，且我们进一步证明了二次型的 $P$ 部分精确等于算术投影 $P(N)$，把定理 7.1 的验证归约为 $\langle D\rangle+\langle K\rangle=D(N)-c_\varphi\mathfrak S=0.20028$ 一个数；**数值上 $T=10$ 给 $0.19905$（差 $0.6\%$）是正面信号，但 $T$-截断未受控（$T\ge14$ 失稳），故不宣称验证定理 7.1**。真正的困难已从"构造 $v_N$"转移为"$K$ 核的数值稳定化 + $v_N$ 衰减的 $\varphi$-设计"，按 §4 可在下一轮解决。
