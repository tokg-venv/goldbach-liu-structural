# Lemma 3.4 可行性研究（2026-12-02）

> 本文档是目标「把 Li–Liu Lemma 3.4 形式化完成」的 Round 1 交付物：论文原文核对、
> Mathlib/grh-compact/仓库现状盘点、路线判定。**只盘点 API 与依赖，不宣称任何未验证结论。**

## 0. 摘要

论文的 Lemma 3.4 建立在 **Lemma 3.3** 上，而 Lemma 3.3 在论文中写着 “For the following results,
see [7]” —— 即 **引用外部标准结果**，论文自身没有证明它。Lemma 3.3 的内容就是 (3.4)（L'/L 的
零点展开）与 (3.5)（单位高度条带内零点计数）。因此严格意义上的“无假设形式化 Lemma 3.4”需要先
补齐三块当前 Mathlib 缺失的设施（见 §2）。本目标的路线判定为：

- **Track 1（先做，主路线）**：把论文引用的 (3.4)、(3.5) 与标准复 Stirling（Gamma 比值界）作为
  **显式参数化假设**（structures），形式化 Lemma 3.4 的 (3.6)/(3.8)/(3.9)，并据此推进 Thm 3.1/3.2
  的围道平移；剩余假设逐条记录。这不是新假设，而是把论文引用的标准结果显式化。
- **Track 2（研究探针）**：尝试用 Mathlib 的 Nevanlinna 值分布 + 已形式化的 L 函数泛函方程推出
  (3.5)，并尝试推出 (3.4)（Hadamard/Mittag-Leffler 型）与 Gamma 的 Stirling 界；风险高，
  作为 Track 1 后的独立探针，失败则输出带证据的 blocked 记录。

## 1. 论文原文（证据）

论文 §3.3 的结构（liu-goldbach.txt 第 860–930 行附近）：

- **Lemma 3.3**（引用 [7]）：对 primitive odd 特征 χ*，其非平凡零点（计重数）满足
  (3.4) `(L'/L)(u,χ*) − (L'/L)(u₀,χ*) = Σ_ρ (1/(u−ρ) − 1/(u₀−ρ))`，级数在 u,u₀ 局部绝对一致收敛；
  (3.5) `#{ρ : t ≤ Im ρ < t+1} ≪ log d_χ(|t|+2)`。
- **Lemma 3.4**（GRH(N) 下）：(3.6) `Z_χ(s)=Σ_γ(1/(s−iγ_χ)−1/(3/2−iγ_χ))` 在 Re s>0 绝对且
  局部一致收敛；(3.8) `g_χ(s)=Z_χ(s)+(2,χ)−(L'/L)(1/2+s)−½[Γ'/Γ(3/4+s/2)−Γ'/Γ(3/2)]+e_χ(1/2+s)−e_χ(2)`；
  (3.9) 紧条带 I 上 `g_χ(σ+it) ≪_I log²N·(|t|+2)`。其中 (3.7) `e_χ(u)=Σ_{p|N,p∤d_χ} χ*(p)log p/(p^u−χ*(p))`。
- Lemma 3.4 的证明：对 (3.6) 配对求和并从 (3.5) 得局部绝对一致收敛；对 (3.8) 用 (3.4) 于
  u=1/2+s、u₀=2，conductor 项相消，再用 `L(u,χ)=L(u,χ*)∏_{p|N,p∤d_χ}(1−χ*(p)p^{-u})` 与 Gamma 项；
  对 (3.9) 按单位高度分组 + 二进求和（用 (3.5)）、Gamma 差用 Stirling、e_χ 用 p^{1/2+δ} 分母估计。
- 用途：Prop 3.2 的 g_χ 全纯（GRH）、Thm 3.1/3.2 的围道平移与竖线增长界 (3.9)，进而 Hexagon/笔记的
  算子侧。REMAINING §二 因此把 Lemma 3.4 列为“总瓶颈”。

## 2. 设施盘点（本仓库 + Mathlib + grh-compact）

### 2.1 可用

- **GRH 已作为定理可用**：`lean/paper/src/GRHAvailable.lean` 从 grh-compact 导出
  `grh_dirichletL_zeros`（`DirichletLZerosOnLine`）、`grh_dirichletL_nonvanishing`、
  `grh_primitive_dirichletL_zeros`（公理仅 propext/Classical.choice/Quot.sound，见 lean/grh-axioms.txt）。
  即：**零点在 Re=1/2、Re>1/2 非零** 无需再假设。
- **Dirichlet L 函数的解析延拓与泛函方程**（Mathlib `NumberTheory/LSeries/DirichletContinuation.lean`）：
  `DirichletCharacter.LFunction`（Hurwitz zeta 组合，全平面亚纯）、`completedLFunction`、`gammaFactor`、
  `rootNumber`、`differentiable_LFunction`（非主特征处处可微）、
  `IsPrimitive.completedLFunction_one_sub`（泛函方程）、`continuousOn_neg_logDeriv_LFunction_of_nontriv`。
- **Nevanlinna 值分布**（Mathlib `Analysis/Complex/ValueDistribution/`）：`characteristic`、
  `FirstMainTheorem`、`SecondMainTheorem`、`Cartan`、`logCounting`/`truncatedLogCounting`
  （对 `Function.locallyFinsupp` 除子的零点计数函数）。
- **仓库已有**：`LogDerivEuler.logDerivEulerExpansion`（Re s>1 的 L'/L Euler 展开）、PN/SN/EN 链、
  `H0Weight`/`PhiSix`/Mellin 反演等；原始/非原特征 API（`primitiveCharacter`、`IsPrimitive`）在 Mathlib 有。

### 2.2 缺失（对 Lemma 3.4 的三处硬缺口）

1. **L 函数条带零点计数 (3.5)**：Mathlib 没有 Riemann–von Mangoldt 型 `N(T)` 计数，也没有把
   Nevanlinna 计数函数接到 Dirichlet L 上的现成结果；需用 completedLFunction 的泛函方程 + 增长界 +
   Nevanlinna（或 argument principle）自建。
2. **Hadamard/Weierstrass 因子分解**：`Analysis/Complex/Hadamard.lean` 是 Hadamard 三圆/三线定理，
   **不是因子分解**；(3.4) 的 Mittag-Leffler 零点展开没有现成工具，需自建（或从增长界+围道积分导出）。
3. **复数 Gamma 的 Stirling 型界**：Mathlib 只有阶乘版 Stirling，没有 `|Γ'/Γ|` 在竖条带上的增长界；
   (3.8)–(3.9) 的 Gamma 差项界需自建或作为显式假设。
   另外 `e_χ` 的有限 Euler 因子恒等式与 `L` 的原/非原特征关系需自写（用现有 API 可行，工作量中等）。

## 3. 路线判定

### 3.1 Track 1（主路线，先做）：条件化形式化 + 精确剩余假设

输入（写成 Lean 的 structures，放在新模块 `Lemma34Hyp.lean`）：

- `H33a`（零点展开）：对 primitive odd χ*，在 Re>0 区域与零点之外，
  `logDeriv (LFunction χ*) u − logDeriv (LFunction χ*) u₀ = Σ' ρ (1/(u−ρ)−1/(u₀−ρ))` 且局部绝对一致收敛；
- `H33b`（零点计数）：存在枚举 `γ : ℕ → ℝ`（按重数、单调）使 `#{n : t ≤ γ n < t+1} ≤ C log(d_χ(|t|+2))`；
- `HGamma`（Stirling）：条带 I 上 `|Γ'/Γ(3/4+s/2) − Γ'/Γ(3/2)| ≤ C log(|t|+2)`。

推出（分轮实现）：(3.6) 的 Z_χ 定义与局部绝对一致收敛； (3.8) 恒等式； (3.9) 界。
然后把 Thm 3.1 的 `PNQuadFormIdentity` 与 Thm 3.2 的 `KNVanishes` 所需的竖线增长/围道平移替换为
“Lemma 3.4 定理 + H33a/H33b/HGamma”，并在 REMAINING/HANDOFF 逐条记录剩余假设（它们对应论文
引用的 [7] + 标准 Stirling）。

### 3.2 Track 2（研究探针，Track 1 后并行/串行尝试）

- `H33b`：先证 completedLFunction 的增长界（用泛函方程与 gamma factor），再用 Nevanlinna
  `truncatedLogCounting`/`characteristic` 从单位条带计数推 (3.5)；若 Gamma 增长界先建好，这条路可能可行。
- `H33a`：尝试 Mathlib 的亚纯函数/除子理论 + 增长界做 Mittag-Leffler；若不可行，记录 blocked 与缺失前置。
- `HGamma`：尝试从 Mathlib 的 Gamma 乘积/Bohr–Mollerup/反射公式推 `|Γ'/Γ|` 界；可行但需自建。

## 4. 轮次计划（估算）

| 轮 | 内容 | 预估 |
|---|---|---|
| R2 | `Lemma34Hyp.lean` 假设 API + `Zchi`/`gchi` 定义骨架，入 lakefile roots | 1–2 |
| R3 | (3.6) Z_χ 局部绝对一致收敛（用 H33b 分组估计） | 2–4 |
| R4 | (3.8) 恒等式（H33a + Euler 因子商 + Gamma 项消去 + e_χ） | 3–6 |
| R5 | (3.9) 增长界（H33b 二进分组 + HGamma + e_χ 估计） | 2–4 |
| R6 | 接入 Thm 3.1/3.2：替换 PNQuadFormIdentity/KNVanishes 假设，逐条记录剩余假设 | 2–4 |
| R7+ | Track 2 探针：HGamma → H33b → H33a（每条独立判 blocked/继续） | 取决于结果 |

## 5. 风险与诚实边界

- 本文档只验证了 API 的存在性/缺失（以 `rg` 检索 Mathlib 与 grh-compact 为依据），**未验证**
  Nevanlinna 路线能真正推出 (3.5)，也未验证 (3.4) 可由现有工具推出。
- Track 1 完成后，Lemma 3.4 仍是“条件于论文引用的 Lemma 3.3 与标准 Stirling”的定理；
  **不得表述为无假设完成**。目标完成的标准是：Track 1 全链入库 + Track 2 的每个缺口都有
  明确结论（证明或带证据的 blocked），且下游 Thm 3.1/3.2 的剩余假设逐条记录。

