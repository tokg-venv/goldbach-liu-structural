# Lean 侧交接（2026-11-30）

**给接手 Lean 形式化的下一位。** 这份文档是自足的：读完它可以直接开工，不需要之前的对话。
相关文件：`VERIFICATION.md`（逐模块的忠实性核对与更正日志）、`BLOCKERS.md`（技术障碍与 API 坑）、
`../docs/REMAINING.md`（剩余路线图）、`../docs/PROGRESS.md`（逐轮记录）。
`sprint/交接-给下一个研究者.md` 的 §6（第二个 §6）是上一轮的 Lean 交接，由本文接续。

---

## 0. 一页速览

- **仓库状态（实测，见 §2）**：构建绿色、审计通过、工作树干净。
- **本轮并入**：Lemma 7.1 的衰减估计 (7.1)；$k$ 重 Mellin 分部积分；Euler 乘积 $P_N$ 在 $\Re w>0$ 上收敛且全纯。
  `KN212_differentiableAt` 与 `EN_differentiableAt_KN212` 不再带 `1<\Re(s+z)$ 这个额外假设。
- **一处必须知道的更正**：`VERIFICATION.md` 里"P_N diverges for Re w < 1"那条"更正"是**错的**，
  它曾导致一条定理陈述多带了一个假设。已在本轮修正并记录，见 §4。
- **2026-12-02 并入（都不依赖 Lemma 3.4，已全部完成）**：
  `LogDerivEuler.lean`（`LogDerivEulerExpansion` 已证）、
  `DeltaN.lean`（$\delta_N$ 定义 + 三个上界 + 三个 `certified_*_deltaN`）、
  `EulerFactor43.lean` + `Lemma43Residue.lean`（(4.5) 完整闭合，含留数形式）、
  `Lemma43Bounds.lean`（(4.7) 上下界，**不经 Mertens**）、
  `BandVanishing.lean`（无权重 $H(n)=0$）、
  `BandVanishingWeighted.lean`（带权 $H(n)=0$，Laplace + Fubini）。详见 §3 与 §5。
- **总瓶颈仍是 Lemma 3.4**（$L$ 函数零点的枚举与计数）。(7.2)、(7.3)、Prop 7.4 的算子侧、
  笔记 Thm 3.1/3.2/6.1 的围道平移都卡在它上面。不要指望先做它。

---

## 1. 构建、审计、提交

```bash
export PATH=~/.elan/bin:$PATH

cd lean/paper && LAKE_JOBS=6 lake build      # 门禁 1：必须 "Build completed successfully"
cd lean && python3 audit_all.py              # 门禁 2：必须 "AUDIT PASSED"
lean/commit.sh <提交信息文件>                 # 依次做：lake build → audit → git add -A . → commit -F → push origin main
```

**规则**（多数来自本项目自己的教训，见 `../docs/PROGRESS.md` 第三、四、六节）：

1. **新模块必须加进 `lean/paper/lakefile.toml` 的 `roots`**，否则不参与构建，但 `audit_all.py` 仍会
   `import` 它（审计脚本从 `src/` 的文件名重新生成 `paper/audit_all.lean`）。
2. **草稿不要放进 `src/`**：`commit.sh` 是 `git add -A .`，会把半成品提交并推送。
3. **验证用 `lake build <Module>`**。`lake env lean 文件 | grep error` 不算验证（Round 36 因此误报过一次通过）。
   开发期用 `lake env lean /path/to/scratch.lean`（文件放在仓库外，例如 `/tmp`）迭代是可以的，
   但并入前必须过 `lake build`。
4. **审计是文本扫描**：`src/` 下任何代码（注释除外）出现 `sorry`、`admit`、`axiom `、`native_decide`、
   `unsafe ` 都会失败；每条 `theorem`/`lemma` 的公理依赖只能是 `propext`、`Classical.choice`、`Quot.sound`。
5. **改一个靠前的模块代价很大**：它的所有下游模块都要重编。Mellin 链有约 45 个模块，
   其中 `MellinPow31.lean` 使用 `maxHeartbeats 8000000`，单文件就要十几分钟。
   **新引理尽量放进链末尾的新模块**（例如 `import MellinBundle`），不要改 `MellinIterate`、`IntervalIBP2` 这类靠前的文件。
6. 文档直接写进仓库，不留 `/tmp`。报告里区分「已验证」「数值证据」「推测」。
7. `./.venv/bin/python` 里有 numpy/scipy/mpmath，不要装新包。`ll_core.py` 只读。

---

## 2. 现状（实测数字）

| 项 | 值 |
|---|---|
| `lake build` | 10014 jobs，`EXIT=0`（2026-12-02 实测，含本轮四个新模块）|
| `audit_all.py` | `AUDIT PASSED`：656 报告 / 654 声明，越权公理 0 |
| 源文件 / 行数 | 172 / 19,425（`src/*.lean`）|
| Lean 版本 | 4.35.0 |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`，位于 `lean/grh-lean/grh/.lake/packages/mathlib` |

查 Mathlib 时注意：**先 `ls` 确认路径存在**。本项目曾因对一个不存在的目录 `grep … 2>/dev/null` 而得出
"Mathlib 没有 Mellin 反演"的错误结论（见 `BLOCKERS.md` 的 "MELLIN INVERSION IS IN MATHLIB" 条目）。

---

## 3. 本轮并入的内容（都在 `namespace BandCollapse` 下）

### 3.1 `MellinIterate.lean`：$k$ 重分部积分

```lean
theorem mellin_iterate_ibp {k : ℕ} {Φ : ℝ → ℂ}
    (hder : ∀ n < k, ∀ x, HasDerivAt (fun y => (deriv^[n]) Φ y) ((deriv^[n+1]) Φ x) x)
    (hcont : ∀ n < k, Continuous (fun y => (deriv^[n+1]) Φ y))
    (hsupp : ∀ n < k, ∀ x, (deriv^[n]) Φ x ≠ 0 → x ∈ Set.Ioo (1/3 : ℝ) (2/3 : ℝ))
    {s : ℂ} (hs : ∀ j < k, s + j ≠ 0) :
    mellin Φ s = ((-1 : ℂ) ^ k / ∏ j ∈ Finset.range k, (s + j)) * mellin (fun y => (deriv^[k]) Φ y) (s + k)
```

即 $\tilde\Phi(s)=\dfrac{(-1)^k}{s(s+1)\cdots(s+k-1)}\,\widetilde{\Phi^{(k)}}(s+k)$。
`docs/PROGRESS.md` Round 46–47 记录"归纳失败 6 次"的就是它。失败原因是对固定的 $\Phi$ 归纳，
归纳假设用不到 `deriv Φ` 上；修法是先证 `have main : ∀ k Φ, …` 再对 $k$ 归纳。
原有的 `mellin_deriv_two`（$k=2$）现在是它的推论，不是重复代码。

### 3.2 `MellinDecaySix.lean`（新模块）：Lemma 7.1 的 (7.1)

```lean
theorem norm_mellin_decay_six {Φ : ℝ → ℂ} {M₆ a b : ℝ} (ha : 0 < a)
    (hder hcont hsupp : "各阶导数存在、连续、支撑在 [1/3, 2/3]，范围是 n < 6；支撑条件是 n ≤ 6")
    (hM : ∀ x, ‖(deriv^[6]) Φ x‖ ≤ M₆) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6
```

即 $\tilde\Phi(\sigma+it)\ll_{\Phi,I}(1+|t|)^{-6}$，对紧区间 $I=[a,b]\subset(0,\infty)$ 上的 $\sigma$ 一致。
证明：六次分部积分，再用 $\lVert s+j\rVert\ge\lvert t\rvert$ 与 $\lVert s+j\rVert\ge\sigma+j$。
同文件还有两个小引理：`norm_prod_complex`（复数有限乘积的范数）和 `prod_le_prod_real`
（非负因子的乘积单调性；见 §8 关于 `MulLeftMono ℝ` 的说明）。

### 3.3 Euler 乘积在 $\Re w>0$ 上：原名字不变，假设从 `1 < w.re` 放宽到 `0 < w.re`

$P_N(w)=\prod_{p>2,\;p\nmid N}\left(1+\dfrac{p^{-w}}{p-2}\right)$。

| 模块 | 定理 | 现在的陈述 |
|---|---|---|
| `PNConv` | `summable_PNprod_term`、`multipliable_PNprod` | 项可和、乘积收敛，$\Re w>0$ |
| `PNFactor` | `summable_log_PNprod`、`PNprod_eq_exp_log` | $P_N=\exp\big(\sum_p\log(1+\cdots)\big)$，$\Re w>0$ |
| `PNLogDeriv` | `norm_deriv_log_PNprod_factor_le`、`summable_PNprod_log_deriv_bound` | 对数导数的一致可和界，在半平面 $\Re y\ge c>0$ 上 |
| `PNProdHol` | `PNprod_differentiableAt` | $P_N$ 在 $\Re s>0$ 全纯 |
| `KN212` | `KN212_differentiableAt` | (2.12) 右端在 $0<\Re s,\Re z<3/2$ 全纯，**无额外假设** |
| `ENConcrete` | `EN_differentiableAt_KN212` | 同上，去掉了 `1 < Re (s + z)` |

**为什么之前停在 $\Re w>1$**：两个界放得太松，不是数学问题。
其一，`summable_PNprod_term` 把 $\frac{p^{-\sigma}}{p-2}$ 放成 $p^{-\sigma}$；用 $\frac{p}{p-2}\le3$ 应得
$3p^{-(1+\sigma)}$。其二，对数界要求 $\lvert z_p\rvert\le\frac13$，只有 $p=3$ 且 $\sigma$ 小时例外；
Mathlib 的 `Complex.norm_log_one_add_le` 只要求 $\lVert z\rVert<1$，那一项通过一个常数乘上可和的权
$p^{-(2+\sigma)}$ 吸收进优函数，所以不需要拆分乘积。

**没有保留并排的 `_pos` 副本**，三个只被旧界使用的引理已删除：
`norm_PNprod_term_le_third`、`norm_inv_PNprod_factor_le`，以及旧陈述的 `summable_PNprod_log_deriv_bound`
（同名定理仍在，陈述换成了新的界）。

**没有变的东西**：`KN212` 仍然只是 (2.12) 的右端，不是论文由 (2.2) 定义的 $K_N$；恒等式 (2.12) 本身未形式化；
`EN_differentiableAt_KN212` 仍以 `g_chi` 的全纯性 `hP` 为假设。

### 3.4 2026-12-02：四个不依赖 Lemma 3.4 的模块

| 模块 | 内容 |
|---|---|
| `LogDerivEuler.lean` | 证 `LogDerivEulerExpansion`：$\mathrm{Re}\,s>1$ 时 $\frac{L'}L(s,\chi)=-\sum_n\Lambda(n)\chi(n)n^{-s}$。走 Mathlib 的 `DirichletCharacter.LSeries_eq_exp_LSeries` + `LSeries_twist_vonMangoldt_eq`，只差把 `LFunction` 换成 `LSeries`、把 $\chi(n)\Lambda(n)$ 换序。另给 $1/2+w$ 形式 `gchi_eq_neg_tsum` 与绝对可和性 `summable_vonMangoldt_mul_chi` |
| `DeltaN.lean` | 定义 `deltaN N = √(𝔖(N)/N)(log N)^{3/2}`；证 `deltaN 90014 < 0.16`、`90026 < 0.16`、`40022 < 0.19879`；由此给出 `certified_*_deltaN`，把 Theorem 7.1 的数值假设从两个减为一个。两个数值输入都在 Lean 内证：`log` 界用 `exp_one_gt_d9` + 四项 Taylor；`C₂ ≤ 0.6628` 用 $\exp(\sum\log)$ + 只算 $p\le47$ 的有限乘积 |
| `BandVanishing.lean` | `lineFourier`、`FourierSupported`、`HlineUnweighted`、`Hweighted`；证无权重 $H(n)=0$（$e^\Xi<n$），带权版以 `FourierSupported Ξ (fun t => g t/(1+σ+it))` 为假设 |
| `EulerFactor43.lean` | (4.5) 的局部代数：$(1-(p-1)^{-2})(1+1/(p(p-2)))=1$、$(p-1)/(p-2)=\frac{p}{p-1}(1+1/(p(p-2)))$、有限集乘积形式 |
| `Lemma43Residue.lean` | **(4.5) 已完成**：奇素因子 finset `D`、`singularSeries` 改写、`PNprod N 1` 到补集实乘积的桥接、`b=a⁻¹`、偶数 $N$ 的 $N/\varphi(N)=2∏_D p/(p-1)$；终装 `singularSeries_mul_PNprod_one`（$S(N)P_N(1)=N/\varphi(N)$，偶数 N）与留数形式 `SN_residue`（沿 $\Re w>1$，$(w-1)S_N(w)\to N/\varphi(N)$） |
| `Lemma43Bounds.lean` | **(4.7) 上下界**：$C_2N/\varphi(N)\le\mathfrak S(N)\le 2N/\varphi(N)$，偶数 $N$ 时为 $\le N/\varphi(N)$；**不经 Mertens**。另证论文原文形式 $\mathfrak S(N)\le(N/\varphi)\log\log N$（当 $\log\log N\ge2$） |
| `ContourShiftMellin.lean` | **(d) Mellin 围道平移层**：`mellinKernel_differentiableOn`、`norm_mellin_pow_le`、**`mellin_vertical_shift`**、`HlineOf`/`HlineOf_shift`（H(n) 的线无关性） |
| `ContourShiftGchi.lean` | `integrable_kernel_line`（衰减核可积）；Euler 展开与 `Γ×Γ` Fubini 未做，见 `docs/LEMMA34-STATUS.md` §三.D |
| `ContourShiftEuler.lean` | **(d) Euler 展开**：`summable_vonMangoldt_rpow`（`ΣΛ(n)n^{-σ}`）、`norm_eulerTerm_le`、`integrable_eulerTerm`、`summable_integral_norm_eulerTerm`、**`gchi_line_expansion`** |
| `ContourSingleSlot.lean` | **(d) 单槽功能封口**：`gchi_single_slot`（`Λ_χ(h) = -Σ Λ(n)χ(n)n^{-1/2}H(n)`） |
| `ContourQuadForm.lean` | **(d) 正交性桥与二次型装配**：`charFactorNat_eq_charAverage`、`charSum_sq_eq_doubleSum`、`charSum_sq_eq_quadForm`、`P_block_eq_quadForm`；`Γ×Γ` Fubini 不再需要 |
| `ContourTruncation.lean` | **(d) 收尾**：`HlineOf_eq_zero_of_band`（带限截断）、`HcontourOf`（两线）、`gchi_contour_finite`、`P_block_contour_eq_quadForm` |
| `BandTest.lean` | **带限全纯测试函数类**：`holBand`（整函数）、`holBand_line_eq_fourierInv`、`holBand_integrable_line`、`holBand_fourierSupported_line`、`holBand_HlineOf_eq_zero` |
| `KModel.lean` | **K 块的具体对象**：`KN`（论文 (2.11)）、`KquadForm`；`KNVanishes` 由此成为具体命题。定理 3.2 仍未证 |
| `Operator.lean` | `PNQuadFormIdentity` 量词已改为 `H : ContourFun → ℕ → ℂ`（旧版右端与 `h` 无关，命题为假）；`PN_collapse`/`T_quadForm_vanishes` 同步 |
| `BandVanishingWeighted.lean` | **带权 $H(n)=0$ 完整推导**：`laplace_integral`（$\int_0^\infty e^{-ru}du=1/r$，$\Re r>0$）、`inv_one_add_eq_laplace`、`Hweighted_eq_zero_of_integrable`（$g\in L^1$、`FourierSupported Ξ g`、$\sigma>-1$、$n>e^\Xi$）；Fubini 用 `integral_integral_swap`，主导函数 $e^{-(1+\sigma)u}\|g(t)\|$ |

**必须知道的边界**：
- `BandVanishingWeighted` 已把带权 $H(n)=0$ 做完；`BandLimitedContour` 再把它的两条前提**导出**：取 Schwartz 密度 $\Psi$ 支撑在 $[-\Xi/(2\pi),\Xi/(2\pi)]$（Mathlib 的 $e^{-2\pi ist}$ 约定），令 $g=\mathcal F^{-1}\Psi$，则 $g\in L^1$ 且 `FourierSupported Ξ g` 自动成立；并给出论文 $\Gamma_N$ 的**双线**形式 `HcontourWeighted`（两线求和）及其消失。桥接引理 `lineFourier_eq_fourier`：$\mathrm{lineFourier}\,f\,\xi=\mathcal F f(\xi/2\pi)$。旧的无权重接口是
  $1/(1+s)=\int_0^\infty e^{-u(1+s)}du$ 加 Fubini，$u\ge0$ 的平移保持正向频率消失；这一步未形式化。
- (4.5) **已闭合**。实现上的关键教训：`Multipliable.prod_mul_tprod_subtype_compl` 要求 `CommGroup`，$\mathbb R$ 乘法不是群（0 无逆），直接拆乘积会在实例搜索里 `whnf` 死循环。正确做法是走加法群 $\mathbb R$ 的 log/`tsum` 拆分（`Summable.sum_add_tsum_compl`），再用 `Real.rexp_tsum_eq_tprod` 取指数。另一个坑：`Real.rexp_tsum_eq_tprod` 的隐式 `f` 在子类型 coercion 上推断会超时，需显式写 `@Real.rexp_tsum_eq_tprod ι f ...`；`sum_add_tsum_compl` 的补集类型是 `↥(Dᶜ)`，与 `{p // p ∉ D}` 只是定义等价，统一用前者可避免 `rw` 失配；
- (4.7) **不需要 Mertens**：真实量级是 $\mathfrak S(N)\asymp N/\varphi(N)$，论文的 $\log\log N$ 来自其证明路线。实现上要注意，本快照的 Mathlib **没有** `IsOrderedMonoid ℝ` / `MulLeftMono ℝ` 实例，`Finset.prod_le_prod`、`tprod_le_one` 对实值乘积不可用；乘积比较要手写（`prod_le_prod_real_odd`，`MellinDecaySix` 里已有 ℕ 版 `prod_le_prod_real`，注意重名），无限乘积比较走加法群（`sum_add_tsum_compl` + `Real.exp_le_exp`）。

---

## 4. 仓库文档里的错误与过期条目

读旧文档时按这张表理解。标 ✅ 的本轮已处理（追加更正或已改），标 ⬜ 的未改，需要时自行更正。

| # | 位置 | 问题 | 状态 |
|---|---|---|---|
| 1 | `VERIFICATION.md` "Correction to the round-101 entry: P_N diverges for Re w < 1" | **数学错误**：说乘积对 $\Re w\le1$ 发散、额外假设"不可移除"。实际因子是 $p^{-w}/(p-2)\sim p^{-1-w}$，对 $\sigma>0$ 绝对收敛。数值（$w=0.8,0.5$ 时部分乘积收敛到 1.717774、2.323363）、论文原文、Lean 三方面一致 | ✅ 末尾追加 Addendum 取代之；原条目留作记录 |
| 2 | `BLOCKERS.md` §1h | 把 $\Re w<1$ 说成条件收敛、"多轮工程"；诊断错误 | ✅ 末尾追加 "§1h is resolved" |
| 3 | `BLOCKERS.md` §2 | `MulLeftMono ℝ` 实例合成失败 | ✅ 末尾追加解法 |
| 4 | `BLOCKERS.md` "Determination (round 26)" | "(7.8) 需要 (3.9) 故受阻" | ✅ 已被其后的 round 27 条目更正 |
| 5 | `REMAINING.md` | "(7.9) 依赖 (3.9)"、"Mathlib 无条带 Hardy 空间" | ✅ 已重写 |
| 6 | `Operator.lean` 的 `LogDerivEulerExpansion` 文档串 | 说 Mathlib "只有 zeta 的 Euler 乘积，没有一般 Dirichlet 特征的"。实际有：`DirichletCharacter.LSeries_eulerProduct`、`LSeries_eulerProduct_exp_log`、`eulerProduct_log_eq_LSeries` | ⬜ 陈述本身仍是 `def`，未证 |
| 7 | `Hexagon.lean` 的 `MatrixElementIdentity` 文档串 | 说算子"住在 Mathlib 没有的条带 Hardy 空间里"。`HardyStrip.lean` 与 Lemma 5.2 已存在 | ⬜ |
| 8 | `Identity.lean` 文档串 | 说模型项 $\sum_k\mathfrak S(kN)J(k)$ "未定义"。`Hexagon.modelSum` 已定义 | ⬜ |
| 9 | `lean/README.md` 的状态表 | 停在"29 条声明"、L1–L4 全部 todo | ⬜ |
| 10 | 仓库根 `README.md` | 两处计数互相矛盾（84 文件/6600 行/281 定理 与 261 定理），都已过期 | ⬜ |
| 11 | `sprint/交接-给下一个研究者.md` | 有两个 "§6"，开头说"Lean 状态以 §6 为准"指的是第二个 | ⬜ |
| 12 | "Mathlib 完全没有零点计数" | 需改写：没有针对 $L$ 函数的零点计数，但有 Nevanlinna 理论（`Analysis/Complex/ValueDistribution/`，含 `Meromorphic`、`logCounting`）。能否用于 Lemma 3.4 **未验证** | ⬜ |

以下几条**核实为仍然成立**：Mathlib 没有 `Complex.Gamma` 的 Stirling 型界
（`Analysis/SpecialFunctions/Stirling.lean` 是定义实 $\Gamma$ 用的序列）；没有 `riemannZeta` 的模长界；
没有 $\Gamma$ 的倍乘公式（只有 `digamma_two_mul`）。

---

## 5. 剩余路线图（不依赖 Lemma 3.4 的部分）

轮数是估计；只有"已并入"的条目有构建和审计作为依据。

| 步 | 目标 | 状态 |
|---|---|---|
| 1 | **(7.9)** $\tilde H_0(\sigma+it)\ll_I(1+|t|)^{-6}$ | ✅ `H0DecayNine`（Rounds 前段）|
| 2 | **(7.5)** 对角积分 $=D(N)$ | ✅ `H0Seven12Diag.seven5_double_contour_eq` |
| 3b | **Lemma 4.3**：$S_N(w)=\mathfrak S(N)\zeta(w)P_N(w)$ | ✅ `H0Seven12SN.SN_eq_eulerProduct` |
| 3c | **(4.6)** $S_N$ 带内增长 | ✅ `H0Seven12Zeta.norm_SN_mul_Htilde0_strip_le` |
| 4 | **(7.12)**，从而 (7.6) | ✅ `H0Seven12Full.seven12_double_contour_eq` |
| 5 | $(R)$ 的 `deltaN` 定义与上界 | ✅ `DeltaN.lean`：三个上界 + `certified_*_deltaN` |
| 6 | (4.5) 无穷乘积装配 $\mathfrak S(N)P_N(1)=N/\varphi(N)$ | ✅ `Lemma43Residue.singularSeries_mul_PNprod_one` / `SN_residue` |
| 7 | (4.7) 界 | ✅ `Lemma43Bounds`：$C_2N/\varphi\le\mathfrak S\le2N/\varphi$（偶数 $N$：$\le N/\varphi$），不经 Mertens |
| 8 | Thm 3.1 带权 $H(n)=0$ 的完整推导 | ✅ `BandVanishingWeighted.Hweighted_eq_zero_of_integrable` |

Lemma 7.2 已完整（1–4 全绿），6–8 也已完成。剩余缺口只在 Lemma 3.4 一侧。
详细设计见 §6。

---

## 6. 下一步的设计说明

### 6.1 (7.9)：注意 (7.1) 并不能直接给出它

(7.12) 要在 $I=[2\sigma,3/2]$ 上用 (7.9)。经 (7.8) 推只能得到 $\Re w=2\sigma$ 这一条线，因为 (7.8) 是在
$2\sigma=\Re w$ 下证的。所以必须对 $H_0$ 本身做，而且要在**每条**竖线 $\Re w>0$ 上有效。

- $H_0$ 在 $0$ 附近不为零（$H_0(y)\to2c_\phi$），而 `mellin_deriv_eq` 绑定在窗口 $[1/3,2/3]$ 上。
- `MeasureTheory.integral_mul_deriv_eq_deriv_mul` 要求 $u$ 在 `tsupport v` 上可微，而
  $u=x\mapsto(x:\mathbb C)^s$ 在 $0$ 处不可微，且 $0\in\mathrm{tsupport}\,H_0$。

**绕开的办法**：在 Fourier 变量 $x$ 里分部积分。先用 Mathlib 的 `mellin_eq_fourier` 把
$\tilde H_0(\sigma+it)$ 写成 $\int_{\mathbb R}H_0(e^x)e^{\sigma x}e^{itx}\,dx$（以该引理的归一化为准，**先 `#check` 它的陈述**），
再以 $u=e^{-itx}$ 分部积分六次，$u$ 处处可微。这需要 $x\mapsto H_0(e^x)e^{\sigma x}$ 的六阶导数可积。

**正则性**：$C_0(y)=\int\varphi(u)\varphi(u+y)\,du$；把 $J_0(y)=\int_0^y\varphi(u)\varphi(y-u)\,du$ 的积分延拓到整条直线
（$\varphi$ 支撑在 $[1/3,2/3]$，所以延拓不改变值），则 $J_0(y)=\int\varphi(u)\varphi(y-u)\,du$，与 $C_0$ 同形。
然后用 `hasDerivAt_integral_of_dominated_loc_of_deriv_le` 在积分号下求导，逐阶归纳。

现有的模型假设 `MellinBundle.PhiModel` 只到二阶导，(7.9) 需要一个到六阶的版本。

**一个容易踩的坑**：`MellinModelC.J0C` 的积分区间是 `Ioc 0 y`，$y$ 出现在上限里，直接对 $y$ 求导会反复受阻。

### 6.2 (7.5)

$\frac1{(2\pi i)^2}\iint\tilde\Phi(s)\overline{\tilde\Phi(z)}\,D_N(s+z)\,ds\,dz=D(N)$。先对 $z$ 逐项反演
$D_N$ 的 Dirichlet 级数（$\sigma\le1/9$ 时 $\sum\Lambda^2(n)n^{-1-\sigma}$ 绝对收敛），再对 $s$ 反演一次。
可复用：`MellinInversion1.mellinInversion_of_window`、Mathlib 的 `mellinInv_mellin_eq`（只要
`MellinConvergent`、竖线可积、`ContinuousAt f x`）、`MellinDecaySix`。

### 6.3 Lemma 4.3

$S_N(w)=\sum_{k\ge1}\mathfrak S(kN)k^{-w}$。由 $\mathfrak S(kN)=\mathfrak S(N)\prod_{p\mid k,\;p\nmid 2N}\frac{p-1}{p-2}$
得 $S_N(w)=\mathfrak S(N)\,\zeta(w)\,P_N(w)$（数值已核对：$N=194,30030,90014$）。所以 3a"把 $P_N$ 延拓到
$\Re w>0$"**已并入**，剩的是 Euler 乘积恒等式、增长界 (4.6)、留数 (4.5) 与界 (4.7)。
Mathlib 可用：`riemannZeta_eulerProduct_tprod`、`EulerProduct.hasSum_eulerProduct_of_summable`、
项目自己的 `EulerProduct.lean`、`riemannZeta_residue_one`。
增长界 (4.6) 没有 Mathlib 现成件；(7.12) 只需要 $|S_N(w)|\ll(1+|t|)^A$、$A<5$。

### 6.4 (7.12)

需要：把乘积围道换成单围道（Fubini + 换元）；把 $w$ 围道从 $2\sigma$ 平移到 $3/2$；在该线上逐项 Mellin 反演。
Mathlib 有矩形 Cauchy 定理 `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`，
但要自己把它接到竖线积分 $\int_{\mathbb R}f(x+it)\,dt$ 和水平边的极限上，这是本步的主要工程。
$w=1$ 处极点可去：`riemannZeta_residue_one` 加 `Beta5` 里 (7.10) 的 $\tilde H_0(1)=0$。
$\tilde H_0$ 的全纯性可用 `mellin_differentiableAt_of_isBigO_rpow`。

### 6.5 $(R)$ 的 $\delta_N$

`Certified.lean` 的 `normT`、`delta` 是任意实变量；Lean 里没有
$\delta_N=\sqrt{\mathfrak S(N)/N}(\log N)^{3/2}$ 的定义，`singularSeries` 已在 `Hexagon.lean`。
定义 `deltaN` 并证 `deltaN 90014 < 0.195586911273` 等三个不等式，证书就从两个数值假设减为一个。
余量 32.54%、13.92%、0.329%：前两个只需粗界，第三个需要 $\mathfrak S$ 到约 $10^{-3}$ 的相对精度。
$Q$ 的严格包络需要对 $L'/L$ 的值做区间算术，不建议在 Lean 里做。

---

## 7. 笔记 B 层与 Hexagon：现状

| 定理 | Lean 里已有的 | 缺口 |
|---|---|---|
| Thm 3.1（$P_N$、$D_N$ 坍缩）| 算术核心 `Collapse`、`QuadForm`；`Operator.PN_collapse`；`LogDerivEulerExpansion` 已证（`LogDerivEuler`）；无权重 $H(n)=0$ 已证（`BandVanishing`）| 围道平移以 `PNQuadFormIdentity` 为假设（需 Lemma 3.4）；带权 $H(n)=0$ 已证（`BandVanishingWeighted`，前提 $g\in L^1$）|
| Thm 3.2（$K_N$ 消失）| 只有假设 `Operator.KNVanishes` | 全部 |
| Cor 3.3（$T_N$ 坍缩）| `Operator.T_quadForm_vanishes` | 四个假设：上两条，加 $D$ 块一致、二次型可加性 |
| Thm 6.1（矩阵元恒等式）| 算术侧 `Identity.lambdaSum`、`Hexagon.modelSum` | `MatrixElementIdentity` 是带抽象 `pairing` 的陈述模板，不含算子；依赖 3.1 与 3.2 |
| Thm 7.1（$(R)$ 的认证反例）| `Certified`、`Quant.not_IsR_of_certificate`、`QuadBound.variational_lower_bound` | `deltaN`；$Q$ 的包络；$\|T_N\|$ 作为算子范数；把 6.1 推广到分段线性测试函数 |

Thm 3.1 里有两块不依赖 Lemma 3.4，可独立做：`LogDerivEulerExpansion`（5–10 轮）与带限消失（4–8 轮）。
但定理整体仍然只能以 `PNQuadFormIdentity` 为假设。

---

## 8. 本轮遇到的 Lean / Mathlib 坑

完整列表在 `BLOCKERS.md` 末尾的 "API notes"。最容易再踩的几条：

- `mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`；`_right` 给 `b * a ≤ c * a`。
  把内层因子的不等式传给外层乘积的引理时，报错信息看起来像名字错误。
- `Finset.prod_le_prod` 需要实例 `[MulLeftMono ℝ]`，合成不出来。用 `MellinDecaySix.prod_le_prod_real`。
- 自然数 cast 出的字面量与字面量是 `ring`、`rw` 眼里不同的原子：`s + ↑2` 对 `s + 2`。
  用 `congr 2 <;> push_cast <;> ring` 收尾。
- `have h : T := by tac₁; tac₂` 里的分号绑定在最内层的 `by` 上， tactic 要分行写。
- Lean 的块注释可嵌套：模块文档串里写 `/-!` 会打开一个关不上的注释。
- `Function.iterate_two` 不存在；`Set.mem_setOf_eq` 已弃用（用 `Set.mem_ofPred_eq`）；
  `norm_neg`、`norm_one`、`one_pow` 在根命名空间。
- `simp only [norm_inv, inv_eq_one_div]` 会先改写范数里面的逆元，使 `norm_inv` 不再匹配。
- `field_simp` 常常直接关掉目标，后面再接 `ring` 会报 "No goals to be solved"。

---

## 9. 诚实边界

- 本轮并入的每条定理都过了 `lake build` 与 `audit_all.py`；陈述层面的核对是并入者自己做的，
  没有经过另一位审查者的对抗性核对。
- §5 的轮数全部是估计。
- §4 第 12 条（Nevanlinna 理论能否帮助 Lemma 3.4）没有验证。
- §6 的设计没有在 Lean 里试过，只核对了所需 Mathlib 引理的存在性与签名。
- 主定理（Li–Liu 的 Goldbach 条件证明）、Lemma 3.4、Prop 7.4、Hexagon Thm 6.1 的算子侧均未形式化。

---

## 10. Lemma 3.4 可行性研究（2026-12-02）

详细报告见 `docs/LEMMA34-FEASIBILITY.md`。要点：

1. 论文 Lemma 3.4 依赖 Lemma 3.3 的 (3.4) L'/L 零点展开与 (3.5) 零点计数，而 Lemma 3.3 是引用 [7] 的标准结果；
2. Mathlib 已有：Dirichlet L 解析延拓/泛函方程（DirichletContinuation）、Nevanlinna 值分布（logCounting/FirstMainTheorem）；
3. Mathlib 缺：L 函数条带零点计数、Hadamard/Weierstrass 因子分解、复Gamma的 Stirling 界。
4. 路线：Track 1 条件化形式化 (3.6)/(3.8)/(3.9) 并接入 Thm 3.1/3.2（剩余假设 = 论文引用的 [7] + Stirling）；Track 2 研究探针尝试消去。

验收标准：每步 lake build + audit + commit.sh；不得把 Track 1 表述为无假设完成。

## 11. Lemma 3.4 完成（2026-12-03，Rounds 120–142）

**结论：Lemma 3.4 的 (3.6)/(3.8)/(3.9) 已在 Lean 中全部形式化**，验收记录见
`docs/LEMMA34-STATUS.md`。

终装定理：

- (3.6) `Zchi_eq_logDeriv`（`Lemma34Zchi.lean`）；
- (3.8) `gchi_eq_lemma34`（`Lemma34Identity.lean`）；
- (3.9) `gchi_growth`（`Lemma34ZeroGrowth.lean`）：**无残余假设**的
  `‖g_χ(σ+it)‖ ≤ C_I·log(N(|t|+2))·(1+log(|t|+2))`。

证明链：`ZeroEnumeration`(3.5) → `zeroCountUpTo_le` → `Zchi_eq_logDeriv` →
`gchi_eq_lemma34`；(3.9) 由 `norm_Zchi_term_le` 逐项界 + 三区求和
（`sum_inv_one_add_abs_sub_le`、`sum_far_le`，点态因子 `Lemma34Region`）+
`summable_of_sum_le`/`Real.tsum_le_of_sum_le` 完成（`Lemma34ZeroGrowth.lean`，
其中 `zero_sum_growth_holds`、`lemma34_residual_holds`、`gchi_growth`）。

剩余假设（论文引用的标准结果，非本目标引入）：

1. `Lemma33Data`：(3.4) Mittag-Leffler 展开 + 复 Stirling（论文引用 [7]）；
2. `heuler`：Euler 因子关系 `(L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）。

仍未做：Thm 3.1/3.2 的围道平移本身（`PNQuadFormIdentity`/`KNVanishes` 仍是抽象假设；
(3.9) 只是其增长输入之一，另需 Mellin/围道积分层），以及 Prop 7.4 与 Hexagon 算子侧。
audit（Rounds 120–142 完成时）：755 reports / 753 declarations，AUDIT PASSED，越权公理 0；当前数字见 §12.4。

## 12. Thm 3.1/3.2 的围道平移（2026-12-03 至 12-05，Rounds 143–158）

P 块侧已闭合，D 块 `hD` 已成为定理，K 块仍是黑箱；Rounds 155–158 补齐了 P 块接口、类限制装配与 `hadd` 的代数部分（见 §12.4）。逐条见 `docs/LEMMA34-STATUS.md` §三.D。

| 层 | 模块 | 关键声明 |
|---|---|---|
| Mellin 竖线平移 | `ContourShiftMellin` / `ContourShiftGchi` | `mellin_vertical_shift`、`gchi_mellin_shift`、`HlineOf` |
| Euler 展开 | `ContourShiftEuler` | `gchi_line_expansion` |
| 单槽封口 | `ContourSingleSlot` | `gchi_single_slot` |
| 正交性 + 二次型 | `ContourQuadForm` | `charFactorNat_eq_charAverage`、`P_block_eq_quadForm` |
| 截断 + 两线 | `ContourTruncation` | `gchi_contour_finite`、`P_block_contour_eq_quadForm` |
| 带限测试类 | `BandTest` | `holBand`、`holBand_HlineOf_eq_zero` |
| D 块（A 案） | `ContourDBlock` | `DquadForm`、`Dbilinear_eq_diag`、`Dbilinear_eq_diagSum` |

D 侧决策：**保留 `Operator.T_quadForm_vanishes` 的抽象形式**，另加 `ContourFun` 版 D 恒等式。
不要把它改写成 `doubleContourDN`/`Ddiag` 表述——那会把 Corollary 3.3 绑死在紧支撑窗口类上，
和 `BandTest.holBand`（整函数、只有 Fourier 支撑）冲突。

D 侧剩余一步（Round 153 时的判断）：`DquadForm`（外层共轭）与 `Dbilinear`（无共轭）的对齐，
需要竖线对称性 `conj ∫ n^{-s}h = ∫ n^{-conj s}h` 作为显式假设，外加 `H(n)` 的一般识别；
这一阻塞在 Round 154 按方案 1 改约定后解除，`hD` 已成为定理（见 §12.3）。

K 侧：`KModel.KN`/`KquadForm` 已定义，Lemma 4.1（`KBlock.signed_sum_eq_Kminus`）已证，
Theorem 3.2（K 块在带限数据上为零）未证。

### 12.1 一个必须知道的解析坑（Round 152 修正）

```lean
  ∫ t : ℝ, f t
    + ∫ t : ℝ, g t
```

**不是**两个积分相加。`∫` 的 body 向右贪婪，实际解析为 `∫ t, (f t + ∫ t, g t)`——
一个积分，第二项是常数。`Operator.Tapply` / `TquadForm` / `Papply` 和
`ContourDBlock.Dapply` / `DquadForm` 都踩过这个坑（Round 151 写的也踩了），
Round 152 已全部加显式括号修正，并在 `ContourDMirror` 里用 `example … := rfl` 钉住。
**以后写两线围道一律加括号。** 注意这不是等价变形：`∫ t, (f t + c)` 与 `∫ f + c` 在
无穷测度上不能随意互换（`integral_add` 要求常数函数也可积，而它在 `volume` 上不可积）。

Round 152 另交付 `ContourDMirror.lean`：`HlineAt`/`HcontourAt`/`MirrorContour`/
`RealContour`，核的 Dirichlet 展开与主导（`Dkernel_mul_eq_tsum`、`norm_dLineTerm_le`、
`summable_integral_norm_dLineTerm`），以及 `Dapply_line_eq_tsum`、`Dapply_eq_tsum`。
剩余：外层 `conj` 的换序；结论形状是
`DquadForm = -Σ Λ²/n·conj(H)·conj(H′)`，`H′=H(conj∘h)`，再用 `RealContour` 收成
`Σ Λ²/n·H·conj H`（即 `hD` 的右端）。镜像配对本身不给出实值性。

### 12.2 外层共轭与一个约定层面的阻塞（Round 153）

`ContourDMirror.lean` 现在有 `DquadForm_eq_tsum`：
`DquadForm = -∑ Λ(n)²/n · conj(H) · conj(H')`（`H=HcontourAt`、`H'=HconjAt`，无条件），
以及 `Dblock_eq_diagSum`：在 `RealContour`（`conj(H')=H`）下等于 `∑ Λ²/n·H·conj H`，即 `hD`。

**阻塞**：`RealContour` 在论文的自然数据上是**假**的。取 `g_σ=(1+σ+it)N^{σ+it}mellinΦ`
（`Φ` 实），`H_σ(g)=2πΦ(n/N)` 为实，但
`conj(H_σ(conj∘g)) = ∫ n^{-σ+it}N^{σ+it}mellinΦ·(1+σ+it)/(1+σ-it)dt`
多一个相位 `e^{2i arctan(t/(1+σ))}`，不等于 `H`。根子是约定：论文的二次型在第二槽取
`conj(h)`，而 `TquadForm` 等价于它的共轭，两者只在 `h` 实时一致。
修法二选一（需拍板）：改第二槽为 `conj h`（并让权取 `1/(1+conj z)`）；或把 `hD` 的右端
改成 `∑ Λ²/n·conj(H)conj(H')`（P 块那边同步换）。

### 12.3 约定改回论文的 `conj z`，`hD` 成为定理（Round 154）

`Operator.kernel` 的第二槽现在是论文的 `z`，核里写 `E_N(s, conj z)/((1+s)(1+conj z))`：
`PN N s (conj z)`、`DN N (s + conj z)`、`K s (conj z)`、权 `(1+s)(1+conj z)`。
`ContourDBlock` 里 `Dkernel`（无共轭，Lemma 7.2 / `Dbilinear` 用）保留，
新增 `DkernelC`（带 `conj z`）并让 `Dapply`/`DquadForm` 用它。

`ContourDMirror.lean`（新约定版）给出
`DquadForm = -∑'_n Λ(n)²/n · K(n)·conj(K(n))`（`K = KcontourAt`，**无实值假设**），
以及带限截断后的 `hD_of_band` / `hD_holds`——后者就是
`Operator.T_quadForm_vanishes` 的 `hD`，已从假设变成定理。

`RealContour`（Round 153 证伪）已删除；`MirrorContour` 保留为注释性定义，
新约定下不需要它：共轭由核的第二槽承担。

### 12.4 Rounds 155–158：P 块接口、类限制装配、`hadd`（2026-12-05）

| 轮 | 模块 | 内容 |
|---|---|---|
| 155 | `ContourPBlock` | `BandContour`（带限围道类，含 `Hreal : HcontourAt = KcontourAt`）、`Pslot`（两线 `g_χ` 围道泛函）、`PquadForm`（P 块二次型）；**`PquadForm_eq_quadForm`**：`BandContour` 上 `PquadForm = quadForm M (fun n => HcontourAt h α β n) (charFactorNat N)` |
| 156 | `ContourAssembly` | 类限制装配：**`PNQuadFormIdentity_on_band`**、**`PN_collapse_on_band`**（带限类上的 Thm 3.1）、**`hD_on_band`**（`hD` 假设作为定理）、`T_quad_zero_on_band`（带限类上的 Cor 3.3，K 块消失与 `hadd` 作为显式类限制假设） |
| 157 | `ContourKernel` | `TapplyKernel`/`TquadFormKernel`（任意核的两线作用与二次型）、`KernelIntegrable`（Li–Liu Prop 5.3 输入打包）、`TapplyKernel_add`/`TapplyKernel_sub`、**`TquadFormKernel_add`**（二次型对核可加） |
| 158 | `ContourKernelBlocks` | 逐点拆分 `kernel N KN = Pkernel + DkernelC + Kkernel`、`KernelIntegrable.add`；**`hadd_holds`**：在三个块的 `KernelIntegrable` 下 `TquadForm N KN = TquadFormKernel Pkernel + DquadForm + KquadFormBlock`。**约定修正**：`Operator.kernel` 的 P 槽由 `PN N s (conj z)` 改为 `PN N s z`（`PN` 已把第二变量的共轭内置；D 槽 `DN (s + conj z)`、K 槽 `K s (conj z)` 不变），§12.3 记录的是改动前的写法 |

审计状态（Round 158 后）：864 reports / 861 declarations，越权公理 0（AUDIT PASSED）。

**仍缺**（与 `docs/LEMMA34-STATUS.md` §三.D、§四一致）：

1. 三个块的 `KernelIntegrable`（Li–Liu Prop 5.3 型解析估计），即 `hadd_holds` 的显式前提；
2. P 块 Fubini 识别 `TquadFormKernel (fun s z => Pkernel N s z) = PquadForm`（`PquadForm_eq_quadForm` 走的是 `P_block_contour_eq_quadForm`，尚未与核二次型对接）；
3. K 块定理 3.2：`KNVanishes` 仍是假设；`KModel.lean` 记录了缺口（论文 Prop 4.4/4.5 的模型围道平移 + 三条 Beta 恒等式在平移围道上的求值）；
4. 最终 Thm 3.1/3.2 的无条件装配。
## 13. K 模型的解析延拓与 Prop 4.4（2026-12-05，Rounds 161–163）

新增 `KModelContinuation.lean`：

- `KminusG`：`K_-` 的 Γ-商延拓；`SNc N w = 𝔖(N)ζ(w)P_N(w)`；`KNc`、`KNc212`；
- `SN_eq_SNc`（`Re w>1`）；`KminusG_eq_Kminus`（Beta 收敛域）；
- `KminusG_Gamma_factorization`（Li–Liu (4.4)）；
- **`KNc_eq_212`**：Prop 4.4 的 `(2.11)=(2.12)` 恒等式（`N>0`、`0<Re s,z<3/2`、`s,z≠1/2`、`s+z≠1`）；
- `betaRegion_disjoint`：`Kminus` 的 Beta 收敛域与 `SN` 的 Euler 乘积收敛域不相交，
  所以围道平移必须用 `KNc`/`KNc212`，不能直接用 `Kminus`。

**仍缺**：定理 3.2（K 块消失）的围道计算；论文该证明是 sketch，第三 Beta 项有障碍
（见 `docs/LEMMA34-STATUS.md` §D.14）。`ContourFinal` 的 `hKvan` 仍是显式假设，不得用
`KModelVacuity` 的空洞为零关闭它。

## 15. K 块数学证明完成（N/2）与 Lean 状态（2026-12-06）

论文 Theorem 3.2 的 K 块问题已在数学上解决：

- 正确阈值是 `e^Ξ≤N/2`（旧 `N²/2` 为假：Li–Liu 的 `v_N` 有 `e^Ξ=2N/3<N²/2` 而 K 值 `−c_φ𝔖(N)≠0`）；
- 精确闭式 `⟨K_N h,h⟩ = Σ_{k≥1}𝔖(kN)F_h(kN)`，其中 `F_h=2Re I_1^h−I_3^h` 是半双线性单尺度 q-form（实值、`C^∞`、`supp⊂[0,2e^Ξ]`、`∫F_h=0`）；故 `e^Ξ≤N/2` 时每项为零；
- 证明路线：eta-尺度恒等式（Abel 正则化）→ Mellin 表示 → 把和变量 `w=s+bar z` 的围道从 `Re w<1` 移到 `Re w>1`（`ζ` 在 `w=1` 的极点由 `∫F_h=0` 消去）→ 逐项 Mellin 反演；sharpness 由下带边集中与 `v_N` 给出；
- 完整证明：`docs/archive/K-block-N2-attack-v2.md`；两轮 adversarial 核验：`docs/archive/K-block-referee-report.md`；论文 `main.tex` 已按 N/2 修订并编译通过。

**Lean 状态**：`ContourFinal.hKvan` 的数学内容已解决，但上述分析证明尚未形式化；`T_N_quadForm_vanishes_on_band_PDI` 仍保留 `hIntK`、`hKvan` 显式假设，不能宣称无条件推论 3.3。形式化是后续独立的大工程。
