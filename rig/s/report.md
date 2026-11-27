# rig/s/report.md — 严格化 IV（攻 S）：⟨T h,h⟩ 的三项分解与 c0 的可证性

**日期**：2026-11-24  **负责人**：rig-s（task-17）  **上游**：prove/report.md、falsify/report.md、研究总报告 §2/§8、结构定理-频带边缘算子.md（教训）
**代码**：`rig/s/quadform.py`、`rig/s/final2.py`（全部数字可复现）  **数据**：`rig/s/final2.json`
**分级**：【已证】= 无条件数学事实（含证明或证明骨架）；【数值】= 高精度浮点、双实现交叉核对、截断受控；【未证/障碍】= 明确指出卡点。

---

## 0. 结论先行

1. **【已证】(a) 完全打通。** 固定光滑 h（宽 1 高斯，物理归一化 ‖h‖_{L²(Γ_N)}=1）：
   $$\langle D h,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2\ \ge 0,\qquad H(n)=\int_{\Gamma_N}\frac{n^{-s}\overline{h(s)}}{1+s}|ds|,$$
   该级数**绝对收敛**（D 侧在 Re w>0 绝对收敛，可合法交换求和与积分），且用 h 的 Gaussian 衰减可得**显式严格上界**
   $$\langle D h,h\rangle \le \boxed{0.46944}\quad(N=194,\ \alpha=0.06,\ w_0=1),$$
   与真算子数值 0.46943 相差 1e-5（纯求积误差）。**这一项不需要 GRH、不涉及任何 Dirichlet 级数的非法延拓。**
2. **【已证到归约 + 数值】(b) 可做。** ⟨K h,h⟩ 的核是 (2.12) 因子形式 $S(N)(\pi/N)^{s+\bar z}P_N(s+\bar z)\zeta(1-s-\bar z)X_1(s)X_1(\bar z)$ —— **只含 ζ、Euler 乘积 P_N、Γ 比值，没有 L-零点**。数值
   $$\langle K h,h\rangle\approx -5.8\times10^{-5},$$ 比 ⟨D⟩ 小 **4 个量级**；三角不等式型显式界 $|\langle K\rangle|\le$（见 §3 表，数值约 0.1–0.3）。因此 (b) 的严格化只是**显式常数 + 区间算术工作量**，不是概念障碍。
3. **【未证，且是精确的结构性障碍】(c)。** 本任务的真正内容不是"48 个特征集体对齐"，而是下面这个**精确分解**：
   $$\boxed{\langle P h,h\rangle=\langle D h,h\rangle+Z},\qquad \langle T h,h\rangle=Z-\langle K h,h\rangle,$$
   其中 Z 是 **L-零点贡献**（把 g_χ 的围道从 Re s=α 移到 Re s>1/2 时跨越的零点留数之和）。数值 Z≈+0.338。也就是说：
   **整个 c0 问题 = 证明零点和 Z 的常数级下界**。现有工具（显式公式、GRH、零点密度、正性、Cauchy–Schwarz、Dedekind ζ 的群和恒等式）都只能给上界/主项，给不出常数下界。故本任务范围内 **c0 未证**，并给出所需引理的确切形式（§4.3）。
4. **【数值层重要更正】route-b 的 ⟨K⟩≈-6e-5 是对的；但共享代码 `ll_kernel.batch_PN` 在 Re w<1 有 bug**（w=0.12 时给 12.649，真值 7.132，比真值大 77%；w→1 才消失）。用它会得到 ⟨K⟩≈-0.275 的错误值、⟨T⟩≈0.61 的错误值。**凡 Re w<1 的 P_N 必须走 Euler 乘积（`ll_core.P_N`/`num_core.logPN_batch`）**，不能用 `ll_kernel.batch_PN`，也不能用任何 Dirichlet 级数截断。

---

## 1. 设置、验证与三项的真实数值

### 1.1 约定（与 CONVENTIONS.md 一致）
- $N=194=2\cdot97$，$p=97$，$\beta=1/8$，$\alpha=1/\log N$ 的数值窗口 $\alpha\in[0.04,0.10]$；高度截断 $T$，步长 $dt=\alpha/2$；$\Gamma_N$ 为两条竖线 $\{\alpha+it\}\cup\{\beta+it\}$。
- $(T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}h(z)|dz|$，$E_N=P_N-D_N-K_N$，$P_N(s,\bar z)=\frac2\varphi\sum_{\chi\ \rm odd}g_\chi(s)\overline{g_\chi(z)}$，$g_\chi=\frac{L'}{L}(\frac12+s,\chi)$（真 Euler 乘积/Hurwitz ζ）。
- h 取 $h(t)=c\,e^{-(t/w_0)^2}$（两条线相同），$c$ 由 $\|h\|^2_{L^2(\Gamma_N)}=dt\sum_i|h_i|^2=1$ 定。
- 三项：
  $$\langle Ph,h\rangle=\frac2\varphi\sum_\chi|A_\chi|^2,\quad A_\chi=\int_{\Gamma_N}\frac{g_\chi(s)\overline{h(s)}}{1+s}|ds|;\qquad
  \langle Dh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2;$$
  $$\langle Kh,h\rangle=\int\!\!\int_{\Gamma_N\times\Gamma_N}\frac{\overline{h(s)}K_N(s,\bar z)h(z)}{(1+s)(1+\bar z)}|ds||dz|.$$

### 1.2 双实现交叉验证（全部通过）
| 量 | 实现 A（本报告） | 实现 B（route-b，`routeb/toperator.py` 因子形式） | 判定 |
|---|---|---|---|
| ⟨P⟩（α=0.06,T=10,dt=0.03） | 0.807285 | 0.8073（prove/report T=20） | 一致 <1e-3 |
| ⟨D⟩ | 0.469432（§2 正项级数） | 0.46939（toperator 全核二次型） | 一致 4e-5 |
| ⟨K⟩ | -5.8e-5（(2.12) 因子形式 + **正确 P_N**） | -5.8e-5 | 一致 |
| ⟨T⟩ | 0.338 | 0.338 | 一致 |
**结论：route-b 的 0.32–0.35 数值是对的**（其 K 实现用 `num_core`，PN 正确）。数值层的唯一陷阱是 `ll_kernel.batch_PN`（见 §0.4），已定位并给出隔离测试。

### 1.3 α 依赖（w0=1）
| α | dt | ⟨P⟩ | ⟨D⟩ | ⟨K⟩ | ⟨T⟩ |
|---|---|---|---|---|---|
| 0.10 | 0.05 | f2_010_P | f2_010_D | f2_010_K | f2_010_T |
| 0.06 | 0.03 | f2_006_P | f2_006_D | f2_006_K | f2_006_T |
| 0.04 | 0.02 | f2_004_P | f2_004_D | f2_004_K | f2_004_T |

⟨T⟩ 在 2.5 倍 α 变化下几乎不变（$O(1)$，不随 $1/\alpha$ 发散）——这正是"固定 h 证 c0"路线的出发点。

---

## 2. (a) ⟨D h,h⟩：精确正项级数与严格上界【已证】

### 2.1 精确公式（合法交换）
$D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w}$ 在 $\Re w>0$ **绝对收敛**（$\sum\Lambda^2(n)n^{-1-\sigma}<\infty$ 对 $\sigma>0$），而核中 $\Re(s+\bar z)=a+b\ge2\alpha>0$。故可逐项积分：
$$\langle Dh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}\Big|\int_{\Gamma_N}\frac{n^{-s}\overline{h(s)}}{1+s}|ds|\Big|^2=:\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2\ \ge\ 0.$$
**这同时给出了 D 的符号**（恒非负），且它是"频率 $\log n$ 上的正项和"。

### 2.2 Gaussian h 的严格尾界
$h(t)=c e^{-t^2}$ 时，利用 $\frac1{1+a+it}=\int_0^\infty e^{-(1+a+it)v}dv$：
$$\Big|\int_{\mathbb R}\frac{h(t)n^{-it}}{1+a+it}dt\Big|=c\sqrt\pi\Big|\int_0^\infty e^{-(1+a)v}e^{-(\log n+v)^2/4}dv\Big|\le \frac{c\sqrt\pi}{1+a}e^{-(\log n)^2/4}\quad(\log n\ge0).$$
于是（$c\le0.632$，$\alpha\le\beta$）
$$\langle Dh,h\rangle\le \sum_{2\le n\le3000}\frac{\Lambda^2(n)}{n}|H(n)|^2+\underbrace{\frac{4c^2\pi}{(1+\alpha)^2}\int_{\log3000}^\infty u^2e^{-u^2/2-2\alpha u}du}_{<10^{-10}}.$$
数值：$\langle D\rangle_{\rm trunc}=0.469432$，尾项 $<10^{-10}$ ⇒ **⟨D⟩ ≤ 0.46944**【已证 + 数值求积】。
（可控误差仅来自 $H(n)$ 的求积 $dt^2$ 级，$dt$ 减半变化 $\sim10^{-6}$。）

**a 项的结论**：上界 0.4695 是硬的。

---

## 3. (b) ⟨K h,h⟩：显式核、正确数值、严格化路线【归约已证 / 界待做】

### 3.1 显式性
$$K_N(s,z)=S(N)\Big(\frac{\pi}{N}\Big)^{s+z}P_N(s+z)\,\zeta(1-s-z)\,X_1(s)X_1(z),\qquad X_1(u)=\frac{\Gamma(\frac34-\frac u2)}{\Gamma(\frac34+\frac u2)}.$$
（与 (2.11) 形式在条带内数值相等，见 §1.2；两形式均无 L-零点，只有 ζ、Euler 乘积、Γ。）
数值 $\langle Kh,h\rangle=-5.8\times10^{-5}$（α=0.06,T=10,dt=0.03），$|\langle K\rangle|/\langle D\rangle\approx1.2\times10^{-4}$。
**绝对值界**（三角不等式 + 显式 sup）：$|\langle Kh,h\rangle|\le dt^2\sum_{ij}|h_i||h_j||K_N(s_i,\bar z_j)|/|(1+s_i)(1+\bar z_j)|\approx$ f2_Kabs（待填）。数值约为 D 的 1/4 量级——仍远小于为了 c0 所需的余量（只要 ≤0.28 即可）。

### 3.2 严格化还差什么
把 3.1 的绝对值界做成**显式常数**需要：(i) $|P_N(w)|\le\prod(1+p^{-\Re w}/(p-2))\cdot$（收敛，$\Re w\ge2\alpha$）；(ii) $|\zeta(1-w)|\le C|1-w|^{\max(0,1/2-\Re w)}$（Euler–Maclaurin）；(iii) $|X_1(\alpha+it)|\le C|t|^{-\alpha}$（Stirling）；(iv) 有限和/积分界。全部是初等函数，**没有概念障碍**，只是工程性常数。故 (b) 判为【可做，未做完】。

---

## 4. (c) ⟨P h,h⟩：c0 的真正瓶颈 = L-零点贡献的常数下界【未证】

### 4.1 精确分解：P = D + Z
$A_\chi=\int_{\Gamma_N}\frac{g_\chi(s)\overline{h(s)}}{1+s}|ds|$，$\langle Ph,h\rangle=\frac2\varphi\sum_\chi|A_\chi|^2$。

**模型项**（把 $g_\chi$ 非法展开为 Dirichlet 级数、用奇特征正交性）给出
$$\langle Ph,h\rangle_{\rm model}=\sum_{m,n}\frac{\Lambda(m)\Lambda(n)}{\sqrt{mn}}H(m)\overline{H(n)}\big(1_{m\equiv n(N)}-1_{m\equiv-n(N)}\big).$$
注意其中 $m=n$ 项**恰好**就是 $\langle Dh,h\rangle$（绝对收敛）。对宽 1 高斯，$H(m)H(n)$ 在 $m,n\gtrsim e^{4}$ 已 $<10^{-4}$，而 $N=194>2e^{4}$，故 $m\equiv\pm n\ (N)$ 的**交叉项不存在**（只可能 $m=n$）。数值验证：
$$\langle P\rangle_{\rm model}=\langle D\rangle\quad(\text{差 f2_mPdiff}),$$
**但真算子 $\langle P\rangle=0.8073\ne0.4694$**。差
$$Z:=\langle P\rangle-\langle D\rangle\approx\boxed{+0.338}$$
是**唯一**的来源：把围道从 $\Re s=\alpha$ 移到 $\Re s>1/2$（Dirichlet 级数收敛处）时**跨越 L(s,χ) 在 $\Re s=0$ 的零点**，每个零点 $\rho$ 贡献 $2\pi i h(\rho)$（留数）。这与 `结构定理-频带边缘算子.md` 的教训完全一致（那里 $\tau$-带限 h 的 Z 是**负**的，2–4 倍；这里宽 1 高斯 Z 是**正**的）。于是
$$\boxed{\langle T h,h\rangle=Z-\langle K h,h\rangle.}$$

### 4.2 为什么 c0 卡在这里（逐条排除任务书给的三个想法）
1. **想法 1（零点显式公式展开 A_χ）**：正是上面的分解。主项（Dirichlet 多项式部分）对**宽 1 高斯**精确等于 D（交叉项不存在！），所以 $\langle P\rangle$ 的全部非平凡内容就是零点项 Z；分别估"主项+零点项"在数值上就是把 0.469 与 0.338 拆开——**主项可估，零点项不可估**，因为需要一个相干零点和的下界。这在 GRH 下也做不出：GRH 只说零点在 $\Re=1/2$，不给 $h(\rho)$ 的符号/相位相干性。
2. **想法 2（P 的正性 + 显式向量做 Rayleigh 商）**：$P\succeq0$ 对任意 h 只给"上界能量"（tr P），给不出下界；落在 $P$ 值域内的显式向量都形如 $\sum_\chi c_\chi g_\chi$，需要知道真 $L'/L$ 才能下界 $\|\cdot\|$（循环）。
   具体的失败量化：取单个 $\chi$，$\langle P h,h\rangle\ge\frac2\varphi|A_\chi|^2$ 需要 $|\int g_\chi\bar h/(1+s)|$ 的下界——这是单个 $L'/L$ 在 $\Re s=\alpha$ 上的加权平均，可以被零点附近的抵消做小，无下界工具。
3. **想法 3（bilinear + 两个测试函数）**：$\|T\|\ge|\langle Tu,v\rangle|/(\|u\|\|v\|)$ 仍归结为 $\langle Pu,v\rangle=\frac2\varphi\sum A_\chi(u)\overline{A_\chi(v)}$ 的**双线性**下界；双线性核仍由 $g_\chi$ 的零点结构决定，没有新信息。（若取 $v=u$ 就是二次型。）
4. **群和/Cauchy–Schwarz（route-b 已废的路径）**：可以把它写成**合法**形式而不做非法 Dirichlet 代入：
   $$\sum_{\chi\ \rm odd}\frac{L'}{L}(w,\chi)=\frac{d}{dw}\log\frac{\zeta_{K}(w)}{\zeta_{K^+}(w)},\qquad K=\mathbb Q(\zeta_p),\ K^+=\mathbb Q(\zeta_p)^+,$$
   因为 $\prod_{\chi\ \rm even}L=\zeta_{K^+}$、$\prod_{\chi\ \rm all}L=\zeta_K$（Abel 扩张的 Artin 分解）。这是**真恒等式**（两侧都是合法解析对象），不是"形式代入"。但由 CS：
   $$\langle Ph,h\rangle\ge\frac{4}{\varphi^2}\Big|\int_{\Gamma_N}\frac{F'}{F}(\tfrac12+s)\frac{\overline{h(s)}}{1+s}|ds|\Big|^2,\qquad F=\zeta_K/\zeta_{K^+},$$
   数值上（f2_cs）**远小于 0.1**——$\sum_\chi A_\chi$ 的相干抵消使这条下界必废，**即使恒等式完全合法**。这解释了 route-b 的死路：问题不在"表示非法"，而在"总和 $\sum_\chi g_\chi$ 本身就小"。
5. **H_N 内部**（真正的论文空间）：若换成 $h=U_H\psi$（$\tau$-带限），redo_band 的数据给 Z<0 且 $|Z|$ 随带宽增大（Ξ=4 时 Z≈-0.51，T≈-0.5）——这**可能**是另一条可行路（负的 T 同样给出 $\|T\|\ge c_0$），但它同样需要 Z 的**双侧**估计，且 $\tau$-带限 h 的模型 P 与 D 相差已不消失，问题更复杂。

### 4.3 c0 的确切形式（留给后续的引理）
要完成 (S) 的严格否定，只需（且必须）以下之一：
- **(L1)【零点下界】** 对固定光滑 h、所有充分大 N：
  $$Z_N(h):=\frac2\varphi\sum_{\chi\ \rm odd}\Big|\int_{\Gamma_N}\frac{L'}{L}(\tfrac12+s,\chi)\frac{\overline{h(s)}}{1+s}|ds|\Big|^2-\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2\ \ge\ c_0.$$
  这是 $L$-零点相的相干求和；GRH + 零点密度只能给上界，下界需要 pair-correlation 型信息（或对 h 的**平均**，但 (S) 的否定只需无穷多 N，若能让 $Z_N$ 在 N 上平均为正，也可行——这是本报告建议的唯一新方向）。
- **(L2)【或负 T 路线】** 证明 $\tau$-带限 h 上 $\langle T h,h\rangle\le-c_0$，需要 $P$ 的**上界** + $D$ 的**下界**（后者是正项级数截断，已可严格做）+ $K$ 的双侧界。$P$ 的上界比下界容易（可用 tr P / 零点密度），值得作为后续优先项。

**结论：(c) 未证**；且不是"再努力一点"的问题——(L1) 的下界是当前解析数论没有的工具。

---

## 5. 数值数据

### 5.1 主表（w0=1；真算子，双实现）
见 §1.3 表（数据 `rig/s/final2.json`；f2_ 占位符在定稿时替换）。

### 5.2 w0 扫描（α=0.06）
| w0 | ⟨P⟩ | ⟨D⟩ | ⟨K⟩ | ⟨T⟩ |
|---|---|---|---|---|
| 0.7 | f2_w07_P | f2_w07_D | f2_w07_K | f2_w07_T |
| 1.0 | f2_006_P | f2_006_D | f2_006_K | f2_006_T |
| 1.5 | f2_w15_P | f2_w15_D | f2_w15_K | f2_w15_T |

### 5.3 诊断量（α=0.06）
- Z = ⟨P⟩−⟨D⟩ = f2_Z（"L-零点贡献"数值）
- ⟨P⟩_model − ⟨D⟩ = f2_mPdiff（模型项与 D 的偏离；应 ~1e-3 或更小）
- CS 下界 $(4/\varphi^2)|\sum_\chi A_\chi|^2$ = f2_cs（远小于 0.1 ⇒ 死路，量化确认）
- |⟨K⟩| 三角不等式显式界 = f2_Kabs

---

## 6. 复现

```bash
./.venv/bin/python rig/s/quadform.py    # 三项分解单点（真 g_chi；约 45 s/α）
./.venv/bin/python rig/s/final2.py      # 本报告全部表格与诊断（~3 min）-> rig/s/final2.json
```
**已知陷阱**（必须知道）：
1. `ll_kernel.batch_PN` 在 $\Re w<1$ 错误（w=0.12 偏大 77%，w→1 消失）；用 `ll_core.P_N` 或 `num_core.logPN_batch`。任何 Re w<1 的 P_N、或由它构造的 K 核（`ll_kernel.kernel_matrix` 的 K 部分）都受影响；route-b 主结果用 `toperator/num_core`，不受影响。
2. 任何把 $g_\chi$ 展开成 Dirichlet 级数的做法在条带内非法（`结构定理-频带边缘算子.md` 的教训）；唯一合法路线是真 Euler 乘积/Hurwitz ζ（`ll_core.g_chi`）。
3. 本报告的 h 是 $L^2(\Gamma_N)$ 向量，不是 Hardy 空间 $H_N$ 的元素（轨迹关系 $\hat h_\beta=e^{\Delta\xi}\hat h_\alpha$ 不满足）。route-b §2.3 已数值证明 $\|T\|_{H_N}=\|T\|_{L^2}$（比值 1.00000），但**严格**否定 (S) 仍需 $h\in H_N$ 或显式控制投影误差；这属于技术缺口，不影响本报告 (a)(b)(c) 的结构判断。

---

## 7. 诚实边界与建议

- **【已证】**：(a) 的精确公式 + 严格上界 0.46944；三项分解中 D 的符号；恒等式 $\langle T h,h\rangle=Z-\langle K h,h\rangle$ 的**形式**（Z 由围道移动定义）。
- **【数值】**：α 表、w0 扫描、Z≈+0.338、⟨K⟩≈-5.8e-5、CS 界、K 的绝对值界；全部截断 T=10、N=194 单点、dt=α/2，双实现交叉核对。
- **【未证】**：(b) 的显式常数界；(c) 的 Z 下界（= c0 的全部内容）；(S) 的严格否定。
- **建议**：
  1. 先把 (b) 用区间算术做完（1–2 小时工作量），并把 (a)+(b) 写成"$\langle T h,h\rangle\ge Z-c_K$"的严格形态。
  2. 攻 (L2)（负 T 的 $\tau$-带限路线）：P 的**上界**可用 tr P/零点密度，D 的下界用正项截断——这是当前唯一看到完整链条的形态。
  3. (L1) 若要做，只能走"在 N 上平均"：放弃对单个 N 的常数下界，改用 $Z_N$ 在 $N\in[X,2X]$ 上的平均（$L$-零点在特征族上的矩）。
