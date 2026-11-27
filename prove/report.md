# prove/report.md — 严格化 I：算子范数下界的解析估计（task-7）

**日期**：2026-11-24  **负责人**：route-b  **上游**：falsify/report.md（数值否定 + H_N 范数= L² 范数）、routeb/report.md（θ≈0.96）
**代码**：prove/lower_bounds.py（本报告全部数字）→ prove/lower_bounds.json
**分级**：【已证】= 无条件数学事实（含明确的证明或证明梗概）；【条件性】= 由明确的分析输入推出；【数值】= 高精度浮点、误差受控；【障碍/推测】= 未证明，指出卡点。

---

## 0. 结论先行

1. **【已证】四条引理**（§1）：Gram 恒等式 $\|P_N\|=\frac2\varphi\lambda_{\max}(G)$；对偶/Rayleigh 下界；**群特征和恒等式**
   $\sum_{\chi\ \rm odd}\frac{L'}{L}(w,\chi)=\frac\varphi2(A_+(w)-A_-(w))$，$A_\pm(w)=\sum_{p^k\equiv\pm1(q)}\log p\,p^{-kw}$，
   由此得到第一条**无条件显式下界** $\|P_N\|\ge\int_{\Gamma_N}|A_+-A_-|^2/|1+s|^2|ds|$；Schur 检验 $\|W\|\le\max_i\sum_j|W_{ij}|\,dt$。
2. **【数值】简单显式测试向量远达不到 $\lambda_{\max}(G)$**：全 1 向量只给 $\|P_N\|$ 的 4.9%–7.9%，
   随机向量 11%–13%，对角线平均 1.1–1.7（绝对量）；顶特征向量在特征空间的相位是**散乱**的（对齐度 $\sim0.02$–0.03）。
   ⇒ **(a) 的困难是"集体对齐"（约 $6$–$9$ 倍的放大），单个字符/简单组合给不出 $c\log N$。**
3. **【数值】(b) 的 Schur 路线明确失败**：显式核的 Schur 行和界 = **1.84–1.96 倍 $\|P_N\|$**（块分解后 1.75–1.96 倍），
   而 (b) 需要 $\le(1-c_2)\|P_N\|\approx0.9\|P_N\|$。**Schur 检验差 ~2 倍，不是 6–12% 的问题**：
   单纯用"逐点绝对值 + A.9/A.10 抵消"无法达到目的。（这个数字比预期更糟，是本次最重要的负面发现。）
4. **【障碍】退而求其次的 $\|T\|\ge c_0>0$**：对**固定**光滑测试函数（宽 1 的高斯），
   $\langle P\rangle\approx0.75$、$\langle D\rangle\approx0.44$、$\langle K\rangle\approx0$、$\langle T\rangle\approx0.32$（$\alpha=0.10\to0.06$ 几乎不变，都是 $O(1)$！）。
   这不随 $1/\alpha$ 发散，所以证明 $|\langle T h,h\rangle|\ge0.1$ 不需要 $\alpha$-级精度——**这是比 (a)(b) 更现实的严格化目标**。
   卡点：(i) $\langle P h,h\rangle$ 是平方和，需要下界（又是集体对齐问题，但这次只需常数）；(ii) $\langle D h,h\rangle$ 需要上界，
   它可由 $D_N(2\alpha+iy)$ 的 Fourier 结构化为**小 $n$ 的有限和**（见 §4），是可做的。
5. **【结论】**：(a) 的完整证明需要处理"集体对齐"，目前既无显式向量也无 Weyl 型估计可用；(b) 用 Schur 不可行，
   需要本质上更强的（利用符号/振荡相消的）估计。**建议把后续火力集中在 §4 的 $c_0$ 目标**。

---

## 1. 已证部分（【已证】）

### 1.1 Gram 恒等式与谱
设 $q=p$（$N=2p$），$\chi$ 取所有奇特征，$a_\chi(s)=g_\chi(s)/(1+s)$，$g_\chi(s)=\frac{L'}{L}(\frac12+s,\chi)$。则
$$P_N(s,\bar z)=\frac2\varphi\sum_{\chi\ \rm odd}a_\chi(s)\overline{a_\chi(z)}\quad\Longrightarrow\quad
\|P_N\|=\frac2\varphi\lambda_{\max}(G),\ \ G_{\chi\psi}=\langle a_\chi,a_\psi\rangle=\int_{\Gamma_N}\frac{g_\chi(s)\overline{g_\psi(s)}}{|1+s|^2}\,|ds| .$$
（$P_N$ 是半正定有限秩算子，秩 $\le\varphi/2$；$G$ 是 $\frac\varphi2\times\frac\varphi2$ Hermite 矩阵。）

### 1.2 对偶/Rayleigh 下界
对任意 $w\in\mathbb C^{\varphi/2}$：$\lambda_{\max}(G)\ge w^HGw/\|w\|^2$；特别地
$\lambda_{\max}\ge\max_\chi G_{\chi\chi}$，$\lambda_{\max}\ge \mathrm{tr}G/(\varphi/2)$。

### 1.3 群特征和恒等式（本报告的新显式工具）
$q$ 奇，$w$ 在条带内：
$$\sum_{\chi\ \rm odd}\frac{L'}{L}(w,\chi)=\frac\varphi2\Big(A_+(w)-A_-(w)\Big),\qquad
A_\pm(w)=\sum_{p^k\equiv\pm1(q)}\log p\,p^{-kw}.$$
**证明**：$\log L(w,\chi)=-\sum_{p,k}\chi(p)^kp^{-kw}/k$，对 $\chi$ 求和与加权 $\chi(-1)$ 求和：
$\sum_\chi\log L=-\varphi\sum_{p^k\equiv1}p^{-kw}/k$，$\sum_\chi\chi(-1)\log L=-\varphi\sum_{p^k\equiv-1}p^{-kw}/k$。
奇数特征 = $\frac12(\text{all}-\chi(-1)\text{-weighted})$，对 $w$ 求导即得。∎
于是**全 1 测试向量的 Rayleigh 商**给出
$$\|P_N\|\ \ge\ \int_{\Gamma_N}\frac{|A_+(w)-A_-(w)|^2}{|1+s|^2}\,|ds|,\qquad w=\tfrac12+s .$$
这是一个**无条件**显式下界（不需要 GRH）。**但数值上它只给到 $\lambda_{\max}$ 的极小部分**（见 §2.2）：
$A_+\approx A_-$（同一组素数按 $\pm1$ 类分解的差），所以这条路线本身远不足以得到 $c\log N$。

### 1.4 Weyl 与 Schur
$\|T_N\|=\|P_N-W\|\ge\|P_N\|-\|W\|$，$W=D_N+K_N$。
对 Hermite $W$：$\|W\|\le\max_i\sum_j|W_{ij}|$；分块后 $\|W\|\le\|(s_{ab})\|_2$，$s_{ab}=\max$ 行和（块 $(a,b)$）。

---

## 2. (a) $\|P_N\|\ge c_1\log N$：分析

### 2.1 数据（N=194，T=20，物理归一化；$\|P\|$ 为离散算子范数）

| $\alpha$ | $dt$ | $\|P\|$ | $\lambda_{\max}(G)$（未乘 $2/\varphi$） | 全 1 向量下界 | 随机向量下界 | 对角平均 | 对齐度 |
|---|---|---|---|---|---|---|---|
| 0.10 | 0.05 | 10.652 | $10226$ | 0.524（4.9%） | 1.18（11.1%） | 1.12 | 0.023 |
| 0.08 | 0.04 | 11.767 | $14120$ | 0.702（6.0%） | 1.40（11.9%） | 1.35 | 0.026 |
| 0.06 | 0.03 | 13.240 | $21183$ | 1.043（7.9%） | 1.77（13.3%） | 1.74 | 0.029 |
| 0.04 | 0.02 | 15.462 | $37110$ | 1.829（11.8%） | 2.48（16.1%） | 2.54 | 0.037 |

（"对齐度" $=|\sum_\chi c_\chi|/\sqrt{\varphi/2}\cdot\sqrt{}$-归一化，顶特征向量各分量相位一致时为 1。）

### 2.2 解读
- 简单向量最多给 12–16%——因为 $\lambda_{\max}(G)$ 比平均对角元大 $6$–$9$ 倍，
  这份放大来自 48 个 $a_\chi$ 的**跨相关集体对齐**（单字符 $a_\chi$ 的 Gram 对角元只有平均量级）。
- 要证明 (a)，必须证明 $\lambda_{\max}(G)\ge c\,(\varphi/2)\log N$，即跨相关 $\langle a_\chi,a_\psi\rangle$ 的某种相干性。
  这不是零点密度能直接给的（零点是各 $\chi$ 独立的）；数值上它似乎来自"每个 $\chi$ 的 $L'/L$ 在 $\alpha$-线上的 $1/\alpha$ 尖峰
  恰好都朝同一方向"——即 $\sum_\chi$ 的相干。**目前没有证明工具；这是 (a) 的真正困难。**
- 若改用 Weyl/Gershgorin：Gershgorin 界（$2/\varphi$ 倍后）见 JSON，数量级与平均对角同量级，也给不出 $c\log N$。

---

## 3. (b) $\|D_N+K_N\|\le(1-c_2)\|P_N\|$：分析（负面）

### 3.1 数据（Schur 行和，物理归一化）

| $\alpha$ | $\|P\|$ | $\|W\|$（精确 Lanczos） | Schur 全行和 | 块 Schur | Schur$/\|P\|$ |
|---|---|---|---|---|---|
| 0.10 | 10.652 | 10.055 | 19.55 | 18.65 | **1.84** |
| 0.08 | 11.767 | 11.038 | 22.38 | 20.63 | **1.90** |
| 0.06 | 13.240 | 12.229 | 25.89 | 23.16 | **1.96** |
| 0.04 | 15.462 | 13.691 | 30.45 | 26.53 | **1.97**（块 1.72） |

**结论**：Schur 检验给 $\|W\|\le1.72$–$1.97\|P\|$，离目标 ($\le0.90\|P\|$) 还差 **2 倍以上**；
块分解几乎没有改善（1.72–1.96）。**因此"逐点绝对值 + A.9/A.10 的 $1/(4\sigma^2)$ 抵消"这一路做不出 (b)。**
原因（可从数据看出）：$\|W\|$ 本身是 $0.89$–$0.94\|P\|$（真值），而 Schur 的绝对值和把
$D+K$ 核的**符号/振荡结构**全部丢弃（$D+K$ 的核在小 $|t-u|$ 处有约 $1/(4\alpha^2)$ 的复数结构，其模可以比组合值大 2 倍）。
要得到 (b)，必须用真正的**相消/振荡**估计（例如把核按 $t-u$ 的 Fourier 频率分解、逐频估计），而不是 Schur。

### 3.2 另一条更弱的可能
若放弃 6–12% 余量、改证 $\|T\|\ge\|P\|-\|W\|$ 中 $\|W\|\le\|P\|-c_0$ 只要有**任何固定余量**：
Schur 给不了（超出 $\|P\|$ 84%）；需要 $\|W\|\le0.99\|P\|$ 的估计——仍远强于 Schur。
**故 (b) 目前不可达。**

---

## 4. 退而求其次：$\|T_N\|\ge c_0>0$（【障碍→建议】）

### 4.1 关键观察：固定光滑测试函数的二次型是 $O(1)$，不随 $1/\alpha$ 发散

取 $h_{(w_0)}(s)=e^{-(t/w_0)^2}$（两条线上的 $t$），在**物理**归一化 $\|h\|^2=dt\sum|h|^2=1$ 下（$N=194$）：

| $\alpha$ | $\langle P h,h\rangle$ | $\langle D h,h\rangle$ | $\langle K h,h\rangle$ | $\langle T h,h\rangle$ |
|---|---|---|---|---|
| 0.10（$w_0=1$） | 0.754 | 0.434 | $-5\times10^{-5}$ | **0.320** |
| 0.08（$w_0=1$） | 0.780 | 0.451 | $-5\times10^{-5}$ | **0.329** |
| 0.06（$w_0=1$） | 0.807 | 0.469 | $-6\times10^{-5}$ | **0.338** |
| 0.04（$w_0=1$） | 0.837 | 0.489 | $-6\times10^{-5}$ | **0.348** |
| 0.10（$w_0=2$） | 0.105 | 0.0206 | — | 0.085 |

即 $\langle T h,h\rangle\approx0.32$–$0.35$ 在 $\alpha$ 从 0.10 变到 0.04（2.5 倍）时**几乎不变**。
由于 (S) 要求 $o(1)$，只要证明对**某个固定** $h$、对**所有充分大 $N$** 有 $\langle T_Nh,h\rangle\ge c_0$（比如 $\ge0.1$），就足以否定 (S)。
这不需要 $\alpha$-级精度，只需 $\langle P h,h\rangle$ 的下界和 $\langle (D+K)h,h\rangle$ 的上界各到常数级精度。
（数值上 $\langle P\rangle-\langle W\rangle = 0.32$，相对精度约 40%——可行。）

### 4.2 具体路线（建议）
1. **$\langle D_Nh,h\rangle$ 的显式上界**：$h$ 的 $t$-Fourier 支撑在 $|\xi|\lesssim1$，故
   $$\langle Dh,h\rangle=\int\!\!\int D_N(2\alpha+i(t-u))\,\frac{h(u)\bar h(t)}{|1+s|^2}\,du\,dt$$
   中 $D_N(2\alpha+iy)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-2\alpha}n^{-iy}$，对 $y$ 的 $|\xi|\lesssim1$ 频段只有
   $n\lesssim e^{2}$ 的项贡献显著（高频被 $h$ 的谱截断）⇒ **化为 $n=2,\dots,20$ 的有限显式和 + 可估尾项**。
   再用 (A.9) 型的 $\sum\Lambda^2(n)n^{-1-2\alpha}=1/(4\alpha^2)+O(1)$（对 $\alpha$ 的一致形式）控制大 $n$ 尾巴。
   **这是最可能做成的一步。**
2. **$\langle K_Nh,h\rangle$ 的显式上界**：$K_N$ 的因子形式（2.12）中 $P_N(w)$（Euler 乘积）、$\zeta(1-w)$、$X_1$ 都有显式界
   （$|P_N(w)|\le C/\mathrm{Re}\,w$ 一致），插值后得 $|\langle Kh,h\rangle|\le C\alpha$ 型（数值上它 $\approx0$，比 $D$ 小 4 个量级）。
3. **$\langle P_Nh,h\rangle$ 的下界**：$\langle Ph,h\rangle=\frac2\varphi\sum_\chi|\langle a_\chi,h\rangle|^2$ 是平方和；
   **单个 $\chi$ 贡献太小**（$2/\varphi$ 因子），但这里只需常数——数值 0.754 来自 48 项之和，
   每项平均 $\sim0.75\cdot\varphi/2/(\ldots)$。**仍需跨 $\chi$ 的集体估计**，但比 (a) 弱得多（只要常数，不要 $\log N$）；
   这是 $c_0$ 路线的第二个卡点。
4. 备选：把 $\langle Ph,h\rangle$ 换成正定下界 $\langle Ph,h\rangle\ge \frac2\varphi\sum_{\chi\in S}|\langle a_\chi,h\rangle|^2$，
   取一个具体的 $\chi$（比如模 97 的最小零点特征），用 GRH + 显式零点估计给 $|\langle a_\chi,h\rangle|^2$ 的下界；
   由于 $2/\varphi\sim10^{-3}$（$N\sim 10^3$）而 $|\langle a_\chi,h\rangle|^2$ 可以 $\sim1/\alpha^2$，
   $\frac2\varphi\cdot\frac1{\alpha^2}\sim\frac{2\log^2N}{N}$——**依然随 $N$ 变小**，所以单个 $\chi$ 不够。
   ⇒ 必须至少要用 $\Omega(\varphi)$ 个 $\chi$ 的相干贡献，这与 (a) 是同一个困难。

---

## 5. 诚实结论与优先级

| 目标 | 状态 | 卡点 |
|---|---|---|
| (a) $\|P_N\|\ge c_1\log N$ | **未证** | 需证 Gram 矩阵的集体对齐（$\lambda_{\max}\ge c(\varphi/2)\log N$）；简单/显式向量只有 5–16% |
| (b) $\|W\|\le(1-c_2)\|P\|$ | **未证；Schur 路线已失败** | Schur 给 1.84–1.96$\|P\|$；需 2 倍改进，本质上是利用 $D+K$ 的振荡相消 |
| 退路 $\|T\|\ge c_0$ | **未证；但有具体可行路线**（§4.2） | $\langle Ph,h\rangle$ 的集体下界（常数级）；$\langle Dh,h\rangle$ 的显式上界（可做） |
| 数值事实（已定） | 【数值】 | $\|T\|_{H_N}=\|T\|_{L^2}\approx0.22/\alpha$；$\theta\approx0.96$ |

**建议**：把下一个 45 分钟花在 §4.2 的 (1)+(2)：把 $\langle D_Nh,h\rangle$、$\langle K_Nh,h\rangle$ 的显式常数上界写出来
（用 $h$ 的谱支撑 + (A.9)）；(3) 的 $\langle P_Nh,h\rangle$ 下界需要新想法，可能是整个"严格化"路线的真正瓶颈。
**在 (3) 解决之前，不应宣称 (S) 已被严格否定。**

## 6. 复现

```bash
./.venv/bin/python prove/lower_bounds.py     # 本报告全部数字 (~6 min) -> prove/lower_bounds.json
```

**数据文件**：prove/lower_bounds.json（每个 $\alpha$ 的 $\|P\|,\|W\|,\|T\|$、显式下界、Schur 界、光滑二次型分解）。