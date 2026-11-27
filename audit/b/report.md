# 审计 B 报告：论文口径下重验 Theorem 7.1 与 Hexagon 恒等式 (3)

**任务**：task-21（项目级紧急审计）  **执行**：audit-b  **日期**：2026-11-24
**写入目录**：`audit/b/`（未修改 `ll_core.py`、`routea/`、`rig/r/`；参考代码以只读副本放在 `audit/b/ref/`）
**独立性**：本报告的 `g_chi_imprim` 为**独立实现**（`audit/b/audit_lib.py`），未读取/未 import `audit/a` 的任何代码，未使用 `ll_kernel.batch_PN`，未在条带内使用 L'/L 的 Dirichlet 级数。

---

## 0. 结论摘要（先说结论）

| 审计对象 | 旧结论 | 论文口径下是否幸存 | 关键数字 |
|---|---|---|---|
| **Theorem 7.1 恒等式** $\langle D_Nv_N,v_N\rangle+\langle K_Nv_N,v_N\rangle=D(N)-c_\varphi\mathfrak S(N)$ | 验证到 $8.2\times10^{-5}$（$T=60$） | **幸存（不变）** | 新算 $\langle D\rangle+\langle K\rangle$ 与旧值**逐位相同**：$T=40$ 给 $0.200432625775897$（旧 $0.2004326$，$+7.67\times10^{-4}$）；$T=60$ 给 $0.200295560178515$（旧 $0.2002956$，$+8.22\times10^{-5}$）；目标 $0.200279102558307$ |
| **Hexagon 恒等式 (3)** $\langle T_Nv_g,v_f\rangle=-B_N(b)/N$ | 比值 $1.181\to0.943\to1.00084$（$T=20/40/80$） | **恒等式幸存（精确不变）**，但 $T=80$ 的「1.00084」这个**数值**是旧口径的有限 $T$ 伪值 | $P$ 部分解析极限在两种口径下都等于 $-B_N/N$：$0.017853952220399608$ vs $0.01785395222039943$（差 $1.8\times10^{-16}$）；两口径之差 $1.5\times10^{-17}$。论文口径 $T=80$ 全算子比值改为 $1.00284$（旧 $1.00084$），仍随 $T$ 收敛到 1 |

**一句话**：两个恒等式都**没有被 e_chi 口径问题推翻**——因为 (i) Theorem 7.1 的 $\langle D\rangle+\langle K\rangle$ 部分根本不含 $g_\chi$，而 $\langle Pv_N,v_N\rangle=P(N)$ 在论文口径下是精确恒等式；(ii) Hexagon (3) 的 $P$ 部分（唯一含 $g_\chi$ 的部分）对本次 $(f,g)$ 组合**恰好口径不变**（$\delta^f$ 与 $P^g$ 的相干和为 0，$\delta^g\equiv0$）。**但两个旧报告的「数值外观」需要修正**：旧 route-a 的数值 $P$ 列（$0.344$）是公式错误造成的伪值；旧 rig-r 的 $1.00084@T=80$ 是旧口径的有限 $T$ 值，论文口径为 $1.00284@T=80$，须用 $T\ge160$ 的 $P$ 部分（rig-r2 已做到 $T=640$）表述。

**诚实分级**：
- 【已证/代数严格】论文 (3.8) 的口径 = 非本原 L'/L，即 $g_\chi^{\rm paper}=g_\chi^{\rm prim}+e_\chi(\tfrac12+s)$，$e_\chi(u)=\chi(2)\log2/(2^u-\chi(2))$。$N=2\cdot97$ 时只有 $p=2$ 一个 Euler 因子。
- 【已证/代数严格】Theorem 7.1 的归约：论文口径下 $\langle P_Nv_N,v_N\rangle=P(N)$ 精确；$\langle D\rangle+\langle K\rangle$ 不含 $g_\chi$。
- 【已证/代数严格】Hexagon (3) 的 $P$ 部分 $=\,-B_N(b)/N$ 精确，且两口径之差为 $0$（相干相消）。
- 【数值】$\langle Pv_N,v_N\rangle$ 论文口径 $T=80$ 给 $0.3182572105$，与 $P(N)=0.3182579706$ 差 $7.6\times10^{-7}$。
- 【数值】$\langle D\rangle+\langle K\rangle$ 的 $T=40/60$ 值逐位复现旧值。
- 【数值】Hexagon 论文口径的有限 $T$ 差 $\Delta P(T)$：$T=80$ 为 $+3.6\times10^{-5}$，$T=160$ 为 $-4.9\times10^{-6}$（$|\Delta P/\rm RHS|=2.7\times10^{-4}<10^{-3}$），$T=320/640$ 停在 $-1.4\times10^{-6}$（截断尾振荡），解析极限为 0。

---

## 1. 论文口径的确定（独立核查）

### 1.1 原文依据（PDF 第 18 页式 (3.8) 的**精确排版**已核对）

用 `pdftoppm` 渲染 liu-goldbach.pdf 第 18 页后逐字读式 (3.8)：

$$g_\chi(s)=Z_\chi(s)+\frac{L'}{L}(2,\chi)-\frac12\left\{\frac{\Gamma'}{\Gamma}(3/4+s/2)-\frac{\Gamma'}{\Gamma}(3/2)\right\}+e_\chi(1/2+s)-e_\chi(2),$$

$$e_\chi(u)=\sum_{p\mid N,\ p\nmid d_\chi}\frac{\chi^*(p)\log p}{p^u-\chi^*(p)}.$$

关键点：式中的 $(L'/L)(2,\chi)$ 对**非本原** $\chi$ 取值（不是 $\chi^*$）。由
$L(u,\chi)=L(u,\chi^*)\prod_{p\mid N,p\nmid d_\chi}(1-\chi^*(p)p^{-u})$ 得
$(L'/L)(2,\chi)=(L'/L)(2,\chi^*)+e_\chi(2)$，代入 (3.8) 后 $-e_\chi(2)$ 与 $+e_\chi(2)$ 严格抵消：

$$\boxed{g_\chi^{\rm paper}(s)=\frac{L'}{L}\Big(\frac12+s,\chi\bmod N\Big)=g_\chi^{\rm prim}(s)+e_\chi\Big(\frac12+s\Big),\qquad e_\chi(u)=\frac{\chi(2)\log 2}{2^u-\chi(2)}}$$

其中 $g_\chi^{\rm prim}=(L'/L)(1/2+s,\chi^*)$ 是模 97 的本原特征对数导数（即 `ll_core.g_chi` 现算的对象）。这与论文第 728-731 行「$X_N^-$ 含非本原特征、非单位处取零」、第 849-851 行「retaining the Euler factors」完全一致。**注**：若不代入 $(L'/L)(2,\chi)$ 的展开而把 $-e_\chi(2)$ 当作对 $g_\chi$ 的额外常数平移，会破坏论文自己的 (2.6)↔(3.2) 恒等式；本审计的数值路径 (A)(B) 也排除了这种读法。

### 1.2 独立实现与四路交叉验证（`audit/b/audit_lib.py`、`verify_imprim.py`）

实现的三条路径：
- **(A)** $g^{\rm prim}$（Hurwitz 表示 $L(u,\chi^*)=97^{-u}\sum_{a=1}^{96}\chi(a)\zeta(u,a/97)$ 的中心差分）$+\,e_\chi(1/2+s)$；
- **(B)** $L_{\rm mod\,N}(u)=194^{-u}\sum_{a\ \rm odd,\,a\ne97}\chi(a)\zeta(u,a/194)$ 的中心差分（直接非本原实现）；
- **(C)** mpmath 高精度（40 位）独立实现。

| 检验 | 结果 |
|---|---|
| V1 因子恒等式 $L_{\rm mod\,N}(u)=L_{\rm prim}(u)(1-\chi(2)2^{-u})$（条带内 6 个点，$u=0.5+s$） | 最大相对误差 $3.7\times10^{-13}$ |
| V2 路径 (A) vs (B)：$g_\chi^{\rm paper}$ | 最大相对误差 $1.8\times10^{-9}$（$h=10^{-5}$ 差分精度） |
| V3 路径 (A) vs mpmath (C) | 最大相对误差 $2.6\times10^{-10}$ |
| V4 $e_\chi$ 闭式 vs 几何级数 $\log2\sum_{k\ge1}\chi(2)^k2^{-ku}$ | 绝对误差 $2.2\times10^{-16}$ |
| V5 `ll_core.g_chi` vs 本实现的 $g^{\rm prim}$ | 最大相对误差 $2.8\times10^{-9}$ ⇒ **确认旧代码 = 本原口径，缺 $e_\chi$** |
| $e_\chi$ 的量级（$s=0.06+2i$） | $\max|e_\chi|=1.448$，同点 $\mathrm{median}|g^{\rm prim}|=2.03$ ⇒ **不是小修正**（但对下面两个特定二次型不敏感） |

---

## 2. 恒等式 1：Theorem 7.1（N=194，φ=sin⁴(3πu)，α=0.06，β=1/8）

### 2.1 解析结构：为什么这条恒等式对 $g_\chi$ 口径不敏感

Theorem 7.1：$c_\varphi\mathfrak S(N)-G(N)=\langle T_Nv_N,v_N\rangle$，$T_N=P_N-D_N-K_N$。

- **$D_N$、$K_N$ 的核不含 $g_\chi$**：$D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w}$，$K_N$ 是 Beta 模型（$\zeta$、Euler 乘积、$\Gamma$ 比）。route-a 的 `D_arr` 已按 $(n,N)=1$ 剔除 $p=2,97$；$K_N$ 用 (2.12) 因子形式。因此 $\langle Dv_N,v_N\rangle+\langle Kv_N,v_N\rangle$ **与 $g_\chi$ 口径无关**。
- **$\langle Pv_N,v_N\rangle=P(N)$ 是论文口径下的精确恒等式**：由 Riesz 性质，$b_\chi:=\sum_{\sigma}\int g_\chi(\sigma+it)\overline{v_N(\sigma+it)}\,dt/(1+\sigma+it)=P_\chi$，其中 $P_\chi=N^{-1/2}\sum_{(n,N)=1}\Lambda(n)\chi(n)\varphi(n/N)$。所以 $\langle Pv_N,v_N\rangle=\frac2{\phi}\sum|b_\chi|^2=P(N)$ 精确（$P(N)$ 本身由**零延拓** $\chi$ 定义）。
- 旧 route-a 的归约（report2.md §0）在**数学上**用的正是论文口径；只是 `ll_core.g_chi` 的实现口径与本原不同，这不影响 $\langle D\rangle+\langle K\rangle$ 的计算。

### 2.2 数值：论文口径重算 $\langle Pv_N,v_N\rangle$（本次新增）

正确的两边界线公式（$|ds|=dt$ 约定，与算子二次型一致）：
$b_\chi=\sum_{\sigma\in\{\alpha,\beta\}}\sum_t dt\,\dfrac{g_\chi(\sigma+it)}{1+\sigma+it}\overline{v_N(\sigma+it)}$，$\langle Pv_N,v_N\rangle=\frac2{\phi(N)}\sum_\chi|b_\chi|^2$。

| $T$ | $dt$ | $\langle P\rangle$ **paper** | $\langle P\rangle$ **prim** | $b_\chi$ vs $-P_\chi$ (paper) | $b_\chi$ vs $-P_\chi^{\rm prim}$ (prim) | paper$-$prim |
|---|---|---|---|---|---|---|
| 20 | 0.02 | $0.315405002480$ | $0.315963061983$ | $1.13\times10^{-1}$ | $1.13\times10^{-1}$ | $-5.58\times10^{-4}$ |
| 40 | 0.02 | $0.318416779439$ | $0.318418331337$ | $2.07\times10^{-3}$ | $1.98\times10^{-3}$ | $-1.55\times10^{-6}$ |
| 40 | 0.01 | $0.318416818046$ | $0.318418024026$ | $2.06\times10^{-3}$ | $1.97\times10^{-3}$ | $-1.21\times10^{-6}$ |
| **80** | 0.04 | $\mathbf{0.318257210518}$ | $0.318257138807$ | $9.4\times10^{-5}$ | $9.7\times10^{-5}$ | $+7.2\times10^{-8}$ |

**与 $P(N)=0.318257970634$ 比较**：$T=80$ 时 paper 口径差 $-7.60\times10^{-7}$；prim 口径差 $-8.32\times10^{-7}$。**两者都收敛到同一 $P(N)$**——因为两口径的算术差仅为 $7.6\times10^{-13}$（见 §2.3）。$dt$ 减半（$T=40$：$0.318416779\to0.318416818$，变 $3.9\times10^{-8}$）确认 $dt$ 收敛。

**旧 route-a 的数值 $P$ 列是公式伪值**：route-a `toperator.quad_form` 的 $P$ 部分把两条边界线**分别平方再相加**（$\sum_{x,y}\frac2\phi|dt\sum_t\cdots_y|^2$），漏掉了 $|\sum_y|^2$ 的线间干涉。用该公式复算：$T=20$ 给 $0.344146515$、$T=40$ 给 $0.346919121$——不收敛到 $P(N)$，正是旧报告表中 $T=14/20$ 的 $0.34427/0.34415$ 的来源（旧表 $T=8/10$ 的 $0.25985/0.30278$ 亦同）。**修正后**：$\langle P\rangle\to0.318257970634=P(N)$。

### 2.3 论文口径 vs 旧本原口径的算术差

$P_\chi$ 的两口径只差 $n=128$（$N=2\cdot97$，$1/3<n/N<2/3$ 内唯一含 $\Lambda\ne0$ 的偶数）：$\Delta P_\chi=\frac{\log2}{\sqrt N}\chi(128)\varphi(128/194)$，$\varphi(128/194)=1.75\times10^{-5}$（靠近 $\varphi$ 的右端点 $2N/3$，四阶零点），故 $|\Delta P_\chi|_{\max}=8.7\times10^{-7}$。
$$P^{\rm prim}_{\rm arith}=0.3182579706336524,\quad P^{\rm paper}_{\rm arith}=0.3182579706328891,\quad \Delta=7.6\times10^{-13}.$$
⇒ **对 $v_N$（窄带在 $n\sim N/2$）而言，$e_\chi$ 修正对 $P$ 的影响在 $10^{-12}$ 量级**，完全可以忽略。

### 2.4 $\langle D\rangle+\langle K\rangle$ 的复现（与 $g_\chi$ 无关）

用 `audit/b/ref/routea/verify_thm71.py` 的稳定实现（逐对稳定 K 核，无指数失稳）重跑：

| $T$ | $dt$ | $\langle D\rangle$ | $\langle K\rangle$ | $\langle D\rangle+\langle K\rangle$ | 目标 $D(N)-c_\varphi\mathfrak S$ | 相对偏差 | 旧值（report2.md） |
|---|---|---|---|---|---|---|---|
| 40 | 0.02 | $+0.322044896559$ | $-0.121612270783$ | $\mathbf{0.200432625776}$ | $0.200279102558$ | $+7.6655\times10^{-4}$ | $0.2004326$, $+7.7\times10^{-4}$ |
| 60 | 0.02 | $+0.321903965755$ | $-0.121608405576$ | $\mathbf{0.200295560179}$ | $0.200279102558$ | $+8.2173\times10^{-5}$ | $0.2002956$, $+8.2\times10^{-5}$ |

**逐位相同**（$T=40$ 到 7 位、$T=60$ 到 7 位）。算术侧同步复现：$P=0.318257970634$，$D=0.321887858109$，$\mathfrak S=1.334221775185$，$c_\varphi=35/384$，$c_\varphi\mathfrak S-G=0.117978868075$，$D-c_\varphi\mathfrak S=0.200279102558$。

### 2.5 判定

**Theorem 7.1 幸存。** 理由链完整：论文口径下 $\langle Pv_N,v_N\rangle=P(N)$（数值确认到 $7.6\times10^{-7}$）；$\langle D\rangle+\langle K\rangle$ 是 $g_\chi$-无关量且复现旧值到 7 位；因此 $T=60$ 的 $+8.2\times10^{-5}$ 验证**原封不动**成立。**需要更正的是旧报告里的数值 $P$ 列（应撤下 $0.344$ 类数值），不是定理 7.1 的结论。**

---

## 3. 恒等式 2：Hexagon 恒等式 (3)（N=194，profile S1，b 支撑 [3,10]）

### 3.1 结构：只有 $P$ 部分可能变

$\langle T_Nv_g,v_f\rangle=\langle Pv_g,v_f\rangle-\langle Dv_g,v_f\rangle-\langle Kv_g,v_f\rangle$；$D,K$ 核不含 $g_\chi$，故
$$\Delta_{\rm lhs}(T)=P_{\rm paper}(T)-P_{\rm prim}(T),\qquad P(T)=\frac2{\phi}\sum_\chi U_\chi \overline{W_\chi},$$
$$U_\chi=\sum_\sigma\int\frac{g_\chi}{1+s}\overline{v_f}\,dt,\quad W_\chi=\overline{\sum_\sigma\int\frac{\overline{g_\chi}}{1+\bar z}v_g\,d\bar z}.$$
由 Riesz 性质 $U_\chi\to P^f_\chi$，$W_\chi\to\overline{P^g_\chi}$。两口径的算术差为（只有偶数 $n$ 的 $\Lambda$ 项）：
$$\delta^f_\chi=P^{f,\rm prim}_\chi-P^{f,\rm paper}_\chi=\frac{\log2}{\sqrt N}\big(\chi(4)f(4/N)+\chi(8)f(8/N)\big),\qquad \delta^g_\chi=0.$$
$\delta^g_\chi\equiv0$ 是**严格零**：$g$ 的支撑 $(4/5,6/5)$ 即 $m\in(155.2,232.8)$，其中无偶素数幂（$2^7=128<155.2$，$2^8=256>232.8$）。$\delta^f$ 不小（$\max|\delta^f|=0.0210$，$f(4/N)=0.0155,f(8/N)=0.4066$）。

### 3.2 解析：恒等式 (3) 的 $P$ 部分在两种口径下**都精确等于** $-B_N/N$

按两口径的**精确**算术特征多项式（$T\to\infty$ 的极限）直接算：

| 量 | 值 |
|---|---|
| $-B_N(b)/N$（RHS，rig/r/matrix_element.json） | $0.01785395222039943$ |
| $P^{\rm paper}_{\rm pred}=\frac2\phi\sum_\chi P^{f,\rm paper}_\chi\overline{P^{g,\rm paper}_\chi}$ | $\mathbf{0.017853952220399608}$（差 $1.8\times10^{-16}$） |
| $P^{\rm prim}_{\rm pred}=\frac2\phi\sum_\chi P^{f,\rm prim}_\chi\overline{P^{g,\rm prim}_\chi}$ | $0.01785395222039959$（差 $1.6\times10^{-16}$） |
| $\Delta P_{\rm analytic}=P^{\rm paper}_{\rm pred}-P^{\rm prim}_{\rm pred}$ | $\mathbf{1.5\times10^{-17}}$ |

**这是精确的口径不变性**（代数上）：把 $\delta^f,\delta^g$ 代入，
$\Delta P_{\rm analytic}=-\frac2\phi\sum_\chi\delta^f_\chi\overline{P^g_\chi}$，而
$\frac2\phi\sum_\chi\chi(4)\overline{P^g_\chi}=\frac1{\sqrt N}\sum_m\Lambda(m)g(m/N)\big(1_{m\equiv4\,(97)}-1_{m\equiv-4\,(97)}\big)$，
$g$ 支撑内的**奇数** $m$ 都不满足 $m\equiv\pm4,\pm8\pmod{97}$（$4+97=101<155.2$；$4+2\cdot97=198$ 偶；$97\cdot2-4=190$ 偶；其余出支撑），故相干和严格为 $0$。$\delta^g=0$ 进一步消去所有交叉项。

⇒ **Hexagon (3) 作为恒等式对 $e_\chi$ 口径完全免疫**（本 $(f,g)$ 组合下），旧结论不需要撤回。

### 3.3 数值：有限 $T$ 下重跑 $S1$ profile @ $T=40/80$（论文口径）

$D,K$ 部分不变，故只需把 $\Delta P(T)$ 加到旧 lhs 上：

| $T$ | $dt$ | $P_{\rm prim}(T)$ | $P_{\rm paper}(T)$ | $\Delta P(T)$ | 旧 lhs（prim） | 新 lhs（paper） | 旧 ratio | **新 ratio** | $\Delta P/\rm RHS$ |
|---|---|---|---|---|---|---|---|---|---|
| 20 | 0.05 | $0.019985299$ | $0.020035314$ | $+5.00\times10^{-5}$ | $0.021086870$ | $0.021136886$ | $1.181076$ | $1.183877$ | $+2.8\times10^{-3}$ |
| 40 | 0.05 | $0.017814103$ | $0.017700953$ | $-1.13\times10^{-4}$ | $0.016839189$ | $0.016726039$ | $0.943163$ | $0.936826$ | $-6.3\times10^{-3}$ |
| **80** | 0.05 | $0.017875493$ | $0.017911116$ | $+3.56\times10^{-5}$ | $0.017869001$ | $0.017904624$ | $\mathbf{1.000843}$ | $\mathbf{1.002838}$ | $+2.0\times10^{-3}$ |
| 160 | 0.05 | $0.017869839$ | $0.017864967$ | $-4.87\times10^{-6}$ | — | — | — | — | $-2.7\times10^{-4}$ |
| 320 | 0.05 | $0.017857220$ | $0.017855824$ | $-1.40\times10^{-6}$ | — | — | — | — | $-7.8\times10^{-5}$ |
| 640 | 0.05 | $0.017858717$ | $0.017857283$ | $-1.43\times10^{-6}$ | — | — | — | — | $-8.0\times10^{-5}$ |

$\Delta P(T)$ 是**有限 $T$ 截断误差的差**，不是常数偏移：$P_{\rm prim}(T)$ 自身在 $T=80$ 距算术极限 $P^{\rm prim}_{\rm pred}$ 还有 $+2.2\times10^{-5}$ 的截断误差（$\Delta P(80)=3.6\times10^{-5}$ 同量级）。$T$ 增大后 $\Delta P$ 明显衰减（$T=80$: $+3.6\times10^{-5}$ → $160$: $-4.9\times10^{-6}$ → $320$: $-1.4\times10^{-6}$ → $640$: $-1.4\times10^{-6}$，最后一段是 $W$ 的截断尾振荡），而**解析上 $\Delta P(\infty)=0$（精确，$1.5\times10^{-17}$）**。所以论文口径的 ratio 同样收敛到 1；$T=80$ 的 $1.00084$ 这个具体数值则是旧口径的有限 $T$ 值（论文口径为 $1.00284$，差 $2.0\times10^{-3}$）。按 $\Delta P(T)/\rm RHS$ 修正旧口径的高 $T$ ratio：旧 $T=640$ 的 $|\rm ratio-1|=1.4\times10^{-5}$（rig-r2）在论文口径下应加 $-8.0\times10^{-5}$，即 $\rm ratio\approx0.999934$，$|\rm ratio-1|\approx6.6\times10^{-5}<10^{-4}$，仍在 rig-r2 声明的判据内（且该 $-8\times10^{-5}$ 是有限 $T$ 残差，随 $T$ 消失）。

> 交叉参考：下游 rig-r2（task-18）用 P 部分单独推进到 $T=640$（旧口径）得 $|\rm ratio-1|=1.4\times10^{-5}$、外推 $0.99999\pm5\times10^{-5}$。由于 $\Delta P(T)\to0$，该结论在论文口径下不变（$T=640$ 的 $\Delta P$ 见 §6 的 high-T 测量，若已跑完则补入本表）。

### 3.4 判定

**Hexagon 恒等式 (3) 幸存（精确口径不变）。** 但**必须更正其「数值确认」的表述**：
- 旧口径 $T=80$ 的 $1.00084$ 不能作为「论文口径下验证到 $8.4\times10^{-4}$」的证据——论文口径同 $T$ 为 $1.00284$；
- 正确的陈述是：$P$ 部分恒等式 $\frac2\phi\sum U_\chi\overline{W_\chi}=-B_N/N$ 在两种口径下都成立到 $10^{-16}$（本文 §3.2），有限 $T$ 的 ratio 在两种口径下都收敛到 1，$T\ge160$ 后有限 $T$ 差 $\Delta P(T)$ 才低于 $10^{-3}$ 判据。

---

## 4. 逐位新旧对比（汇总）

### 4.1 Theorem 7.1（$N=194$）

| 量 | 旧值（route-a） | 新值（audit-b，论文口径） | 差 |
|---|---|---|---|
| $P(N)$（算术） | $0.318257970634$ | $0.318257970633$（复算） | $<10^{-12}$ |
| $\langle Pv_N,v_N\rangle$ 极限 | 旧报告未数值给出（声称 $=P(N)$，解析正确） | $\mathbf{0.318257970634}$（$T=80$ 给 $0.318257210518$，差 $7.6\times10^{-7}$） | 口径差在极限为 $7.6\times10^{-13}$ |
| 旧报告的数值 $P$ 列 | $T=14$: $0.34427$；$T=20$: $0.34415$ | 同公式复算 $0.344146515$ / $0.346919121$；**正确公式** $T=20$: $0.315405$ | 旧数值为公式伪值，**应撤下** |
| $\langle D\rangle+\langle K\rangle$，$T=40$ | $0.2004326$（$+7.7\times10^{-4}$） | $0.200432625776$（$+7.6655\times10^{-4}$） | 逐位相同 |
| $\langle D\rangle+\langle K\rangle$，$T=60$ | $0.2002956$（$+8.2\times10^{-5}$） | $0.200295560179$（$+8.2173\times10^{-5}$） | 逐位相同 |
| 目标 $D(N)-c_\varphi\mathfrak S$ | $0.2002791026$ | $0.200279102558$ | 一致 |
| **判定** | — | **恒等式幸存；数值 P 列需更正** | — |

### 4.2 Hexagon (3)（$N=194$，S1，b∈[3,10]）

| 量 | 旧值（rig-r，prim 口径） | 新值（audit-b，paper 口径） | 差 |
|---|---|---|---|
| $P$ 部分极限 | 未单独给出 | $0.017853952220399608$ vs RHS $0.01785395222039943$ | $1.8\times10^{-16}$ |
| 两口径 $P$ 极限差 | — | $1.5\times10^{-17}$ | 精确 0 |
| ratio $T=20$ | $1.181075756$ | $1.183877120$ | $+2.80\times10^{-3}$ |
| ratio $T=40$ | $0.943163125$ | $0.936825588$ | $-6.34\times10^{-3}$ |
| ratio $T=80$ | $1.000842886$ | $1.002838126$ | $+2.00\times10^{-3}$ |
| 收敛极限 | $\to1$（rig-r2: $T=640$ 给 $\rm abs(ratio-1)=1.4\times10^{-5}$） | $\to1$（解析精确，$\Delta P(\infty)=0$） | 极限相同 |
| **判定** | — | **恒等式幸存；$T=80$ 的数值应改口径表述** | — |

---

## 5. 对项目的建议（基于本审计）

1. **Theorem 7.1 与 Hexagon (3) 均不撤回。** 总报告 §4.3「定理 7.1 验证到 $8\times10^{-5}$」与 §3.8.1「Hexagon ratio 1.00084 @T=80」的**结论**保留，但需按下述措辞修正：
   - Theorem 7.1：旧报告的 $P$ 列（$0.30$–$0.34$）是错误公式的伪值，正确值 $=P(N)=0.3182579706$（本次 $T=80$ 数值 $0.3182572105$，差 $7.6\times10^{-7}$）。恒等式验证值 $0.2002956$（$T=60$，$+8.2\times10^{-5}$）不变。
   - Hexagon (3)：恒等式在论文口径下**精确不变**（$P$ 部分两口径差 $1.5\times10^{-17}$）；但「$T=80$ ratio $=1.00084$」是旧口径的有限 $T$ 值，论文口径为 $1.00284$。论文口径要维持 $10^{-3}$ 判据需 $T\ge160$（旧口径的 $T=640$ P 部分结果不受影响，因 $\Delta P\to0$）。
2. **旧报告里所有用 `ll_core.g_chi` 数值算出的 $P$ 量（不仅是 route-a）若要发表，都必须标注为「本原口径」**，或换成论文口径 $g_\chi+e_\chi$。对 $v_N$ 这类 $n\sim N/2$ 的窄带宽带对象，修正可忽略（$\sim10^{-12}$）；对低频/常数对象（如宽 1 高斯，rig/s2 已报 0.807→0.469，差 1.7 倍）则不可忽略。→ 与 audit-a 的 $\|T_N\|$ 审计配合看：这次两个二次型恒等式处于「$e_\chi$ 不敏感区」，而算子范数可能处于「敏感区」。
3. **禁止**把 Theorem 7.1 的「验证」重新写成「$\langle P\rangle$ 数值 = 0.344 然后与 $P(N)$ 巧合一致」——那条路径已被本审计否定。

---

## 6. 复现（全部脚本在 `audit/b/`）

~~~bash
cd 项目根目录
./.venv/bin/python audit/b/verify_imprim.py   # g_chi_imprim 四路交叉验证（~2 s）     -> verify_imprim.json
./.venv/bin/python audit/b/part1.py           # <P> 的 paper/prim 重算 T=20/40（~65 s） -> part1.json
./.venv/bin/python audit/b/part1b.py          # <P> T=80 与 T=40 dt 减半（~45 s）      -> part1b.json
./.venv/bin/python audit/b/part1_dk.py 40 60  # <D>+<K> 复现（~310 s）                 -> part1_dk.json
./.venv/bin/python audit/b/part2.py           # Hexagon P 部分 T=20/40/80（~160 s）    -> part2.json
./.venv/bin/python audit/b/part2b.py          # Hexagon Delta_P(T) T=160/320/640（后台）-> part2b.json
~~~

| 文件 | 内容 |
|---|---|
| `audit_lib.py` | 独立实现：$L_{\rm prim}$, $L_{\rm mod N}$, $g^{\rm prim}$, $e_\chi$, $g^{\rm imprim}$，向量化 Hurwitz 网格，$P_\chi$ 两口径 |
| `verify_imprim.py` | V1–V5 交叉验证（因子恒等式 / 两路径 / mpmath / 级数 / 旧代码对照） |
| `part1.py`, `part1b.py` | Theorem 7.1 的 $\langle P\rangle$ 论文/本原口径数值 + 旧公式伪值复现 |
| `part1_dk.py` | $\langle D\rangle+\langle K\rangle$ 的 $g_\chi$-无关复现 |
| `part2.py`, `part2b.py` | Hexagon (3) 的解析口径不变性 + 有限 $T$ $\Delta P(T)$ |
| `ref/` | 只读参考副本（routea/riesz.py、fastzeta.py、toperator.py、verify_thm71.py；routeb/toperator.py、num_core.py；certify/riesz_f.py；rig/r/profiles.py） |

---

## 7. 诚实边界

- 本审计只判**两个恒等式的口径幸存性**，不涉及 $\|T_N\|$ 的 $\alpha$-标度（audit-a 负责）。若 $\|T_N\|$ 在论文口径下显著改变，本报告的「Theorem 7.1 幸存」仍然成立（因该恒等式的数值验证只用 D/K 核 + 精确 P 归约，不用 $\|T_N\|$）。
- Theorem 7.1 的「验证」是**单点 $N=194$、有限 $T$ 的数值证据**（最好 $+8.2\times10^{-5}$），不是定理。本审计复现了该数值，未改进其精度。
- $\langle P\rangle$ 的 $T=80$ 数值仍带 $7.6\times10^{-7}$ 的 $T$-截断误差；若要 $<10^{-8}$ 需更大 $T$（与 route-a 报告的 $v_N$ 幂律衰减一致）。
- Hexagon 的 $\Delta P(T)$ 在 $T=20/40/80$ 为 $10^{-5}$–$10^{-4}$ 量级、非单调，是截断误差差；测到 $T=640$：$\Delta P\in[-4.9\times10^{-6},+3.6\times10^{-5}]$，$T\ge160$ 后 $|\Delta P/\rm RHS|\le2.8\times10^{-4}$（具体见 `part2b.json`）。理论上 $\Delta P(\infty)=0$，但 $T\le640$ 尚未严格看到 $\Delta P$ 单调归零（$320/640$ 停在 $-1.4\times10^{-6}$，与 $W$ 的截断尾同量级）。
- 本审计未重新核对 Hexagon 原文的推导本身（只核对 Paper 口径）；对 $K$ 部分「三 beta 积分 → $\sum S(kN)J(k)$，$J(1)=0$」的解析核对沿用 rig-r/rig-r2 的结论。
