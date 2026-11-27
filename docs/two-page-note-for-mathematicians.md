# 关于 Li–Liu 条件性哥德巴赫证明中两个谱假设的注记

> ## ⚠️ 本稿已被后续实验部分证伪/修正（2026-11-25）— 请先读 `当前有效结论.md`
>
> 1. **§2「(S) 恰好紧」（1.14 vs 1.1547）是巧合**：逐点 64/129 违反最紧 (S)，c_∞=1.199；唯一 PASS 点 30030 是 𝔖=5.12 高合成数。
> 2. **§2「(S) 未知、数值倾向成立」需拆分**：最紧形式数值 FAIL；h=loglog N 的弱形式数值成立（ρ≈0.25–0.90）、严格未定。
> 3. **§3 命题为真但证明路径非法**：g_χ 的 Dirichlet 级数在条带 Re≤1/8 不收敛，须改走 Gram 分解 + 单变量围道右移到 σ∈(1/2,3/4)；K 的真实消失阈值是 **e^Ξ<N²/2** 而非 N/2。经 A 路验证 Test #0 PASS。
> 4. **§5 引用编号错误**：arXiv:2611.00788 是 VC 维论文；Hexagon 实为 hexagonmath.org/2611.00788（镜像 aiXiv:2611.02301），Li–Liu 无 arXiv ID。
> 5. **§7「dt=0.1」不覆盖 129 点**：实际 125 个是 dt=0.2；T=10 低估 1.6%。
>
> 修正后的完整论证见 `当前有效结论.md`、`sprint/总报告-ABCDEF.md`、`sprint/A/proof.md`。

**致读者**：以下是一份两页的说明，目的是让熟悉解析数论的读者快速判断两件事——(i) 一个关于算子 $T_N$ 的结构恒等式是否已知/平凡；(ii) 证明 $(S)$ 的精确障碍在哪里。全部数值结论均标注为数值，**没有任何严格证明**（除 §3 的结构恒等式）。

---

## 1. 设定（取自 Li–Liu, arXiv 2026-11-13）

$N$ 偶数，$\alpha=\alpha_N=1/\log N$，$\beta=1/8$，$\Gamma_N=\{\alpha+it\}_{t\in\mathbb R}\cup\{\beta+it\}$，$g_\chi(s)=\frac{L'}{L}(\frac12+s,\chi)$，$\varphi=\varphi(N)$，$\mathfrak S(N)$ 为奇异级数。$X_N^-$ 为模 $N$ 的**全部**奇特征（含非本原；在非单位处取 0）。

$$(T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}h(z)\,|dz|,\qquad E_N=P_N-D_N-K_N,$$
$$P_N(s,\bar z)=\frac2\varphi\sum_{\chi\in X_N^-}g_\chi(s)\overline{g_\chi(z)},\qquad D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)\,n^{-1-w},$$

$K_N$ 为显式连续模型项（(2.11)/(2.12)，三个 Beta 积分）。$T_N$ 是 $H_N=H^2(\Gamma_N)$ 上的紧自伴 Hilbert–Schmidt 算子。论文证明：若 $\mathrm{GRH}(N)$ 且

$$(S):\quad \|T_N\|\le\frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}},\quad \eta_N=\frac{h^2(\log N)^3}{N\mathfrak S(N)},\ h(N)\to\infty;\qquad
(R):\quad \|T_N\|\le\delta_N:=\sqrt{\tfrac{\mathfrak S(N)}{N}}(\log N)^{3/2},$$

则每个充分大的偶数 $N$ 是两素数之和。$(R)\Rightarrow(S)$，故 $(R)$ 更强。

---

## 2. 结论摘要

| 命题 | 状态 | 依据 |
|---|---|---|
| $\|T_N\|/\delta_N\approx1.14$（有界，不随 $N$ 增长） | 数值 | $129$ 个 $N\in[2986,38026]$，$\alpha=1/\log N$，$\beta=1/8$ |
| $(R)$ 失败 | 数值不支持（跨边界）+ 文献中有渐近论证（阈值双指数） | 见 §5 |
| $(S)$ 成立 | **未知**。数值倾向成立 | 同上 |
| $\langle T_Nh,h\rangle=0$（带限 $h$） | **已证** | §3 |

**关键数值巧合**：$(S)$ 在 $\eta=1/4$ 处的门槛为 $\delta_N/(2\sqrt{\eta(1-\eta)})=\delta_N/0.866=1.1547\,\delta_N$，与实测 $\bar c\approx1.14$ 相差 $1.3\%$。若这不是巧合，则论文的 $(S)$ 阈值是按 $\|T_N\|$ 的实际大小标定的——**$(S)$ 恰好是紧的**。

值得注意的推论：若 $(S)$ 为真，则 Li–Liu 证明中的 $\mathrm{GRH}\Rightarrow$ Goldbach 成立（$(S)$ 是较弱的那条腿）。故 $(S)$ 的真假决定了该条件性证明是否有效。

---

## 3. 结构恒等式（本注记的主要新内容）

**定理.** 设 $h\in L^2(\Gamma_N)$ 的 $t$-方向 Fourier 变换支撑于 $|\xi|\le\Xi$，且 $e^\Xi<N/2$。则在 $\mathrm{GRH}(N)$ 下

$$\boxed{\ \langle P_Nh,h\rangle=\langle D_Nh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2,\qquad \langle K_Nh,h\rangle=0,\qquad\langle T_Nh,h\rangle=0\ }$$

其中 $H(n)=\int_{\Gamma_N}\frac{n^{-s}\overline{h(s)}}{1+s}|ds|$。

**证明骨架.**

*(i) $P=D$.* 由 $g_\chi$ 的 Dirichlet 展开与奇特征正交性 $\frac2\varphi\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf 1_{m\equiv n}-\mathbf 1_{m\equiv -n}\pmod N$，
$$\langle P_Nh,h\rangle=\sum_{m,n}\frac{\Lambda(m)\Lambda(n)}{\sqrt{mn}}H(m)\overline{H(n)}\big(\mathbf 1_{m\equiv n}-\mathbf 1_{m\equiv-n}\big).$$
若 $e^\Xi<N/2$，则 $H(n)$ 在 $|\log n|\ge\Xi$ 处为零（因 $\int_{\Gamma_N}n^{-s}\overline{h(s)}(1+s)^{-1}ds$ 的 $t$-积分只探测 $\log n$），故 $m\equiv n,\ m\ne n\Rightarrow\max(m,n)\ge N$、$m\equiv-n\Rightarrow m+n\ge N$ 均不可能。余下 $m=n$ 即 $\langle D_Nh,h\rangle$。围道移动的合法性来自 $\mathrm{GRH}(N)$（$g_\chi$ 在 $\{\Re s>0\}$ 全纯），同论文命题 3.2。

*(ii) $K=0$.* 用阶跃公式
$$\int_{\Re s=c}\frac{\overline{h(s)}A^{-s}}{1+s}ds=i\sqrt{2\pi}\,A\int_{-\infty}^{-\log A}\overline{\psi(\xi)}e^{(1+2c)\xi}d\xi\qquad(A>0),$$
右端在 $A\ge e^\Xi$ 时**为零**。由 (2.11) 的尺度展开 $K_N=\sum_{k\ge1}\mathfrak S(kN)(kN)^{-w}K_-(s,w-s)$（$K_-$ 为三个 Beta 积分），带限 $e^\Xi<N/2$ 使三项全部消失：前两项的变量满足 $A'=(x+kN)kN\ge k^2N^2>N/2$；第三项要求 $x\cdot kN<N/2$ 与 $(kN-x)\cdot kN<N/2$ 同时成立，相加得 $k^2N^2<N$，矛盾。$\square$

**注.** 该恒等式解释了论文的设计：$\|T_N\|$ 的全部质量位于频带边缘。数值上，$T_N$ 的顶特征向量有 $91\%$ 的能量在 $|\xi|>\log 97$（$N=194$）。论文的检验向量 $v_N$ 的 $\tau$-支撑是 $[-\log(2N/3),-\log(N/3)]$，即频率窗口 $[\log N-0.405,\log N+0.405]$，**宽度仅 $\ln 2$，恰好跨在阈值 $\log(N/2)$ 上**；权重 $\varphi$ 支撑在 $[1/3,2/3]$ 正是为此设计。

---

## 4. 证明 $(S)$ 的精确障碍

需证 $\|T_N\|\le\mathfrak S/(2h)$ 对所有大 $N$。三项的量级（$N=2986$，$\alpha=1/\log N$；以 $\|h\|=1$ 的典型方向计）：

$$\langle P\rangle=1.207,\qquad \langle D\rangle=2.383,\qquad \langle K\rangle=-1.200,\qquad \langle T\rangle=0.024.$$

即**每一项都是残差的 $50$–$100$ 倍**，残差来自 $20$–$53$ 倍的相消。因此任何逐项绝对值的估计（三角不等式、Schur 检验、Cauchy–Schwarz）都无望：

- $\|P\|_{HS}\le\mathrm{tr}P$：损失 $3.8\times$；$\|D\|_{HS}\le\mathrm{tr}D$：损失 $5.3\times$；三角不等式另损失 $10.3\times$；全链损失约一个 $\log N$（$N=194$ 处 $26.7\times$）。
- $P$ 与 $D+K$ 的顶特征向量重叠 **$0.976$**——上界链条丢掉的是「整个主方向被抵消」，这是逐项估计看不见的。

**需要的是 $2$–$5\%$ 精度的相消控制，且需对 $N$ 一致。** 这是本问题的核心障碍。

已排除的路线（供避免重复）：带限类上的 $K$ 二次型恒为 $0$（§3）；「模型抵消」类构造（两个相反位移，Hexagon 型）的输出上限为 $\lesssim1/(z\sqrt{20})\to0$；$48$ 维特征子空间上的集体对齐需 $\lambda_{\max}((D+K)\vert_{\rm span})=11.97\le5.46$，实际相反；点值下界随 $N$ 衰减；Hilbert–Schmidt＋有效秩因 $\mathrm{rank}=\infty$ 而空。

### 4.5 一个可能的改写：$\|T_N\|$ = $P_N$ 的频带外泄漏

数值上（$N=2986$，$\alpha=1/\log N$）：$P_N$ 的 Gram 矩阵有效秩仅 **$9$–$15$**，且其顶特征向量 $u_k=\sum_\chi v_k(\chi)g_\chi$ 的能量集中在 $|\xi|\approx2$–$7$，**即 $\log(N/2)\approx7.3$ 以下的带限区**；相反，$T_N$ 的顶特征向量有 **$91\%$** 能量在 $|\xi|>\log(N/2)$（$N=194$ 时为 $\log 97$）。

结合 §3 的恒等式，得到一张结构图：

$$\boxed{\ P_N\ \text{的主方向在频带内（那里 } T_N\equiv0\text{）；}\ T_N\ \text{的范数来自 } P_N\ \text{在频带外的泄漏}\ }$$

即 $P_N$ 的主导质量落在 $D_N$ 把它精确抵消掉的地方，而 $T_N$ 剩下的范数来自 $P_N$ 很弱的高频尾巴。这定量解释了为何 $\|T_N\|\approx\|P_N\|/30$。

形式化地：设 $\Pi$ 为带限子空间上的正交投影。由 §3，自伴性给出

$$\Pi T_N\Pi=0\qquad\Longrightarrow\qquad T_N=\begin{pmatrix}0&A\\ A^*&B\end{pmatrix},\quad A=\Pi T_N(I-\Pi),\ B=(I-\Pi)T_N(I-\Pi),$$

故 $\|T_N\|^2\le2\|A\|^2+2\|B\|^2$。**问题因此变成：估计交叉块 $A$ 与高频块 $B$。**

---

### 4.6 一个可能更易处理的充分条件（Hilbert–Schmidt）

记 $\delta_N=\sqrt{\mathfrak S(N)/N}(\log N)^{3/2}$，$\bar c=\|T_N\|/\delta_N$。**数值上 $\bar c\approx1.2$ 在 $N\in[3\cdot10^3,10^6]$ 上有界**（$80$ 个 $2p$ 点，log-log 斜率 $-0.016\pm0.010$）。

注意 $(S)$ 的门槛 $\mathfrak S/(2h)=\delta_N\cdot\dfrac{\sqrt N}{2h(\log N)^{3/2}}$，故 $\bar c$ 有界（哪怕常数很大）就足以推出 $(S)$。于是

$$\boxed{\ \|T_N\|\le\|T_N\|_{HS}=\Big(\iint_{\Gamma_N^2}\frac{|E_N(s,\bar z)|^2}{|1+s|^2|1+\bar z|^2}|ds||dz|\Big)^{1/2}\le C\,\delta_N\ \Longrightarrow\ (S)\ }$$

**这是一个纯积分估计，不涉及算子论。** 数值上 $\|T_N\|_{HS}/\delta_N=2.914,\,2.867,\,2.738,\,2.984,\,2.797$（$N=2986,\ldots,22054$）。

**但必须说明**：$\|P_N\|_{HS}$ 远大于 $\|T_N\|_{HS}$，所以这个积分同样需要 $P$ 与 $D+K$ 的相消；它不是「绕过障碍」，只是把障碍换成了一个可能更容易做分部积分、或更容易用 $E_N$ 显式结构的形状。

---

## 5. 关于 $(R)$

Hexagon:2611.00788v1（4 页，标注 AI 生成）声称在 $\mathrm{GRH}$ 下反驳 $(R)$：对任意 $D>0$，每个充分大区间内存在 $N$ 使 $\sqrt N\|T_N\|>(\log N)^D$。其机制为
$$\langle T_Nv_g,v_f\rangle=-\frac1N B_N(b),\qquad B_N(b)=\sum_{(m,N)=1}\Lambda(m)b(m)[\Lambda(N-m)-\Lambda(N+m)],$$
配合 Maier 矩阵法与 Buchstab 函数取 $|B_N(b)|\gg H$。我们逐行核验并重写了该论证（1733 行），未发现错误；唯一的实质缺口（$A_+\ge0\Rightarrow A_-\ge B_N$）可补，一处笔误（$\Phi_f=\sqrt u f$，非 $uf$）不影响结论。

**但该论证的阈值是双指数**：需 $\log z>2C_u/c(u)$，而 $c(u)=\omega(u)-\omega(u+1)$ 超指数小（$c(50)\le6.8\times10^{-43}$），故 $\log_{10}\log_{10}\log_{10}X_0\ge42.9$。**定理为真但对任何现实 $N$ 无内容**；它与我们的数值（$N\le3.8\times10^4$）无冲突，因为构造在 $X\sim10^4$ 处退化（$z=1.47<2$，$M\gg N/20$）。

**结论**：$(R)$ 大概率假（数值跨边界、均值超 $14\%$；另有上述渐近论证），但「$\|T_N\|/\delta_N$ 是否有界」这一点在 $N>e^{10}$ 上只有两个样本点（$N=22054$：$1.162$；$N=30030$：$0.806$），尚不足以下结论。

---

## 6. 希望读者判断的三个问题

1. **§3 的恒等式是否已知？** 若是，请指出出处；若否，它是否给出了研究 $T_N$ 的正确切入面（即所有信息都在频带边缘）？
2. **$\bar c\approx1.1547$ 是否为必然？** 实测 $\|T_N\|/\delta_N\approx1.14$，而 $1/(2\sqrt{\eta(1-\eta)})$ 在 $\eta=1/4$ 处恰为 $1.1547$。若 $(S)$ 的阈值就是 $\|T_N\|$ 的实际大小，则 $(S)$ 是紧的，且「为何取 $\eta_N$ 这一形式」有了解释。
3. **$(S)$ 可否由频带边缘结构证明？** 由 §3，$T_N$ 在 $\log N$ 以下为零，全部质量在 $[\log N-0.4,\log N+0.4]$。是否可能在此窗口上把 $T_N$ 化为一个显式的、可估的算子（例如 $K_N$ 在频带边缘的符号，或 $P_N$ 的 Gram 在主方向上的显式值）？

---

## 7. 数值方法与可靠性

$\Gamma_N$ 上取 $t\in[-T,T]$、步长 $dt=0.1$（$T=10$；$T=20$ 对照使 $\|T_N\|$ 变化 $+1.6\%$，方向偏保守），得 $2N_t$ 维矩阵；$P_N$ 用精确低秩 Gram $G=dt\cdot AA^H$，$\|P_N\|=\frac2\varphi\lambda_{\max}(G)$；$L'/L$ 用 Hurwitz $\zeta$ 的真围道值（非 Dirichlet 级数）。

校验：(a) $\delta_N(30030)=0.4323102395875476$ 与论文附录 B 印出的 $0.432310239587548$ 逐位一致（15 位）；(b) 两条独立代码路径在 $\alpha=0.06,N=194$ 重建 $\|T\|=3.473367$ vs 独立证书 $3.47309$；(c) Hermitian 误差 $\le1.3\times10^{-13}$。

**须声明的三次修正**（免得读者误引）：早期曾报 $\|T_N\|\approx0.216\log N$（把固定 $N$ 的 $\alpha$-扫描外推到 $N$ 方向，错）与 $\|T_N\|=1.269$ 常数平台（$D_N$ 的 $p=2$ 局部项被重复扣除，错）。现值为第三条路径，由两条独立管线验证。

**$\beta$ 敏感性**：$\beta=1/8\to1/4$ 使 $\|T_N\|$ 下降 $31$–$42\%$（$N=2986$：$0.621\to0.358$）。论文固定 $\beta=1/8$，故上述比较在论文设定下合法；但 $\|T_N\|\approx1.2\delta_N$ 只是 $\beta=1/8$、$N=2p$ 族的经验事实，**不是普适律**。

---

## 8. 开放问题（若上式成立）

若 $(S)$ 最终被证明，则 Li–Liu 的 $\mathrm{GRH}\Rightarrow$Goldbach 成立；若被反驳，则该路线失效而 $(S)$ 的谱解释值得独立研究。无论如何，§3 的恒等式与 §4 的障碍量化应可作为后续工作的起点。
