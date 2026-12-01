# `02_VerticalContourShift.lean` 逐行详解与审稿人问答手册

对应代码文件：[02_VerticalContourShift.lean](02_VerticalContourShift.lean)（共 195 行，已替换为最小精确 import，编译 0 报错 0 警告）。

---

## 一、先用一句话看懂整个文件在干嘛

如果复函数 $g : \mathbb C \to E$（$E$ 是任意复赋范空间，最常见就是 $\mathbb C$）在竖带 $a \le \Re z \le b$ 上连续、内部 $(a,b)\times\mathbb R$ 全纯，并且上下两头（$\Im z = \pm T \to \pm\infty$）衰减到 $0$，那么把竖直积分路径从 $\Re z = a$ 平移到 $\Re z = b$，积分值不变：

$$\int_{-\infty}^{\infty} g(a + it)\,dt = \int_{-\infty}^{\infty} g(b + it)\,dt.$$

整个文件只包含**两个公开定理 + 一个私有辅助引理**：
1. `Complex.verticalIntegral_eq_of_differentiableOn_strip`（第 37–112 行）：最一般版本，直接以「两条竖线可积 + 上下水平边积分趋于 0」为前提；
2. `integrable_of_continuous_decay_sq`（第 114–148 行，私有）：如果实变量连续函数在 $|t|\ge 1$ 上被 $C/(1+|t|)^2$ 控制，那它全局可积；
3. `Complex.verticalIntegral_eq_of_decay_sq`（第 151–191 行）：实用特化版，只要在竖带上满足一致界 $\|g(\sigma+it)\| \le C/(1+|t|)^2$，自动推出竖线可积与水平边趋于 0，再调用定理 1 结束。

---

## 二、逐行/逐块拆解

### 第 1–30 行：引入依赖与类型上下文

| 行号 | 代码含义 | 为什么要这样写 |
|---|---|---|
| 1–3 | `import Mathlib.Analysis.Complex.CauchyIntegral`<br>`import Mathlib.Analysis.MellinTransform`<br>`import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` | 最小精确导入：`CauchyIntegral` 提供矩形 Cauchy 定理；`MellinTransform` 提供 `Complex.VerticalIntegrable`（定义就是 `Integrable (fun t => g (a + t * I))`）；`ImproperIntegrals` 提供 `integrable_inv_one_add_sq`（$(1+t^2)^{-1}$ 可积）与 `intervalIntegral_tendsto_integral`。 |
| 23–24 | `open MeasureTheory Filter`<br>`open scoped Topology Complex` | 打开常用命名空间，避免满屏写 `Filter.Tendsto`、`Complex.I`、`𝓝`、`×ℂ`。注意 `×ℂ` 是复平面上的矩形区域记号：`A ×ℂ B = {z : ℂ \| z.re ∈ A ∧ z.im ∈ B}`。 |
| 26–30 | `namespace Complex` ... `variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]` | 放进 `Complex` 命名空间，与 `CauchyIntegral.lean` 保持一致。取一般复赋范空间 `E`（而不写死 `ℂ`），因为 Mathlib 的矩形 Cauchy 定理本身就对任意 `E` 成立；而且**不需要 `[CompleteSpace E]`**（实测 Lean 确认完全用不到完备性）。 |

---

### 第 37–112 行：主定理 `verticalIntegral_eq_of_differentiableOn_strip`

#### 声明部分（第 37–44 行）
- `hab : a ≤ b`：左边界在右边界左侧（允许 $a = b$，此时平凡成立）；
- `hcont : ContinuousOn g (Set.Icc a b ×ℂ Set.univ)`：在闭竖带 $[a,b] \times \mathbb R$ 上连续；
- `hhol : DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.univ)`：在开竖带 $(a,b) \times \mathbb R$ 上复可微（全纯）；
- `hint_a`, `hint_b : VerticalIntegrable g a / b`：两条竖直边界线上勒贝格可积；
- `htop`, `hbot`：顶边 $\int_a^b g(x + iT)\,dx \to 0$、底边 $\int_a^b g(x - iT)\,dx \to 0$（当 $T \to +\infty$）；
- 结论：`∫ t : ℝ, g (a + t * I) = ∫ t : ℝ, g (b + t * I)`。

#### 第 1 步（第 45–81 行）：有限矩形 $[a,b] \times [-T, T]$ 上的 Cauchy 定理 `hrect`
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 45–50 | `have hrect : ∀ T : ℝ, 0 < T → ...` | 证明对任意高度 $T > 0$，两条竖边积分差（乘以 $i$）等于顶边减底边。 |
| 51–56 | `set z := a + (-T) * I`, `set w := b + T * I` | 取矩形的左下角 $z = a - iT$ 和右上角 $w = b + iT$，并用 `simp` 记下它们的实部 `hzre`/`hwre` 和虚部 `hzim`/`hwim`。 |
| 57–62 | `have hsub_closed : uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ Icc a b ×ℂ univ` | 闭矩形包含在闭竖带里。Mathlib 矩形 Cauchy 定理用的是无序闭区间 `Set.uIcc`；因为 `a ≤ b`，`Set.uIcc_of_le hab` 把 `uIcc a b` 化为 `Icc a b`。 |
| 63–69 | `have hsub_open : Ioo (min z.re w.re) (max z.re w.re) ×ℂ ... ⊆ Ioo a b ×ℂ univ` | 开矩形包含在开竖带里，用 `min_eq_left hab` 和 `max_eq_right hab` 把 `min a b` 化为 `a`、`max a b` 化为 `b`。 |
| 70–71 | `have hcauchy := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn ...` | 调用 Mathlib 的矩形 Cauchy–Goursat 定理，得到：<br>`(底边 - 顶边) + I • 右边 - I • 左边 = 0`。 |
| 72–73 | `simp only [hzre, ...]` + `rw [smul_sub]` | 把 `z.re, w.re, z.im, w.im` 全部代换成 `a, b, -T, T`，并把 `I • (右边 - 左边)` 展开成 `I • 右边 - I • 左边`。 |
| 74–81 | `calc ... := by abel` / `rw [hcauchy]` / `add_zero` | 纯加法群移项：把 `(底边 - 顶边) + I • 右边 - I • 左边 = 0` 移成 `I • 右边 - I • 左边 = 顶边 - 底边`。因为 `E` 只是一般加法群（不是环），所以用 `abel` 而不是 `ring`。 |

#### 第 2 步（第 82–112 行）：令 $T \to +\infty$ 取极限
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 82–87 | `hvert_a`, `hvert_b` | 调 `intervalIntegral_tendsto_integral`：既然竖线全局可积，那么 $\int_{-T}^{T} \to \int_{-\infty}^{\infty}$（因为 `-T → -∞` 即 `tendsto_neg_atTop_atBot`，`T → +∞` 即 `tendsto_id`）。 |
| 88–93 | `hlim_lhs` | 由减法和数乘的连续性，左边 `I • (∫_{-T}^T g(b+iy) - ∫_{-T}^T g(a+iy))` 收敛到 `I • (∫_ℝ g(b+iy) - ∫_ℝ g(a+iy))`。 |
| 94–98 | `hlim_rhs` | 右边 `顶边 - 底边` 收敛到 `0 - 0 = 0`（`htop.sub hbot`）。 |
| 99–105 | `hlim_lhs'` | 因为对所有 $T > 0$ 有 `左边 = 右边`（`hrect`），用 `Tendsto.congr'`（最终相等的函数极限相同）推出左边也收敛到 `0`。 |
| 106–108 | `hzero` | `tendsto_nhds_unique`：Hausdorff 空间极限唯一，所以 `I • (∫_b - ∫_a) = 0`。 |
| 109–112 | `hdiff` + `exact` | 由 `smul_eq_zero` 和 `I_ne_zero`（$i \ne 0$）消掉 $i$，得 `∫_b - ∫_a = 0`，即 `∫_a = ∫_b`。 |

---

### 第 114–148 行：辅助引理 `integrable_of_continuous_decay_sq`

**目的**：把「连续 + 在 $|t| \ge 1$ 上被 $C/(1+|t|)^2$ 控制」转成 Mathlib 的 `Integrable h`。

| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 114 | `omit [NormedSpace ℂ E] in` | 告诉 Lean 这个引理只用到范数，用不到复数标量乘法，避免「未使用的 section 变量」警告。 |
| 118–119 | `obtain ⟨M, hM⟩ := (isCompact_Icc ...).exists_bound_of_continuousOn ...` | 闭区间 $[-1, 1]$ 是紧集，连续函数在紧集上有界：$\forall t \in [-1, 1], \|h(t)\| \le M$。 |
| 120–122 | `let K := max (2 * max M 0) C` + `hdom` | 造一个统一的控制函数 $K(1+t^2)^{-1}$，它由 `integrable_inv_one_add_sq.const_mul K` 保证可积。 |
| 123 | `refine hdom.mono' hcont.aestronglyMeasurable ...` | 用控制收敛/比较判别法 `Integrable.mono'`：只要证明处处 $\|h(t)\| \le K(1+t^2)^{-1}$ 且 $h$ 几乎处处强可测（连续自动满足），$h$ 就可积。 |
| 124–132 | 分支 1：`1 ≤ \|t\|` | 因为 $1 + t^2 \le 1 + 2|t| + t^2 = (1+|t|)^2$，取倒数反号得 $(1+|t|)^{-2} \le (1+t^2)^{-1}$，乘 $C \le K$ 即得。 |
| 133–148 | 分支 2：`\|t\| < 1` | 此时 $t \in [-1,1]$，故 $\|h(t)\| \le \max(M,0)$；又 $1 + t^2 \le 2$，所以 $1/2 \le (1+t^2)^{-1}$，从而 $\max(M,0) = 2\max(M,0)\cdot \frac12 \le K(1+t^2)^{-1}$。 |

---

### 第 150–191 行：实用版定理 `verticalIntegral_eq_of_decay_sq`

| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 157–161 | `hcont_line` | 沿任意固定 $\sigma \in [a,b]$，复合映射 $t \mapsto g(\sigma+it)$ 连续（把竖带上的 `ContinuousOn` 复合到直线映射 $t \mapsto \sigma+it$）。 |
| 162–167 | `hint_a`, `hint_b` | 把上面的 `integrable_of_continuous_decay_sq` 分别用在 $\sigma = a$ 和 $\sigma = b$，得到 `VerticalIntegrable g a` 和 `VerticalIntegrable g b`。 |
| 168–171 | `hlim_zero` | 证明当 $T \to +\infty$ 时，上界 $(C / (1+T)^2)\cdot |b-a| \to 0$。 |
| 172–180 | `htop` | 证明顶边积分趋于 $0$：先转成范数趋于 $0$（`tendsto_zero_iff_norm_tendsto_zero`），再用夹逼定理 `squeeze_zero'`；对 $T \ge 1$，积分范数 $\le$ 被积函数上界 $\times$ 区间长度（`intervalIntegral.norm_integral_le_of_norm_le_const`）。 |
| 181–190 | `hbot` | 证明底边积分趋于 $0$，和 `htop` 完全对称，只是 $T$ 换成了 $-T$（利用 $|-T| = T$）。 |
| 191 | `exact verticalIntegral_eq_of_differentiableOn_strip ...` | 直接调用主定理收尾！ |

---

## 三、审稿人常见提问与应答参考（用你自己的话答）

1. **Q：这个定理应该放 `CauchyIntegral.lean` 还是 `MellinTransform.lean`？**
   - 答：核心定理用 `Complex.VerticalIntegrable`（定义在 `MellinTransform.lean`）和 `integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`（定义在 `CauchyIntegral.lean`），`MellinTransform.lean` 已经导入了 `CauchyIntegral`（或者反过来不想让 `CauchyIntegral` 依赖 `MellinTransform`），所以放 `MellinTransform.lean`（或者新建一个小文件 `Analysis/Complex/VerticalContour.lean`）最不会引入循环依赖。如果审稿人希望放 `CauchyIntegral.lean`，只要把 `VerticalIntegrable g a` 展开成 `Integrable fun t : ℝ => g (a + t * I)` 即可。
2. **Q：为什么不把 `htop`/`hbot` 合并成一条 `Tendsto (fun T => ...) (cocompact ℝ) (𝓝 0)`，或者要求 `O((1+|t|)^(-1-ε))`？**
   - 答：拆成 `htop` 和 `hbot` 是为了兼容上下衰减不对称的函数（比如带指数因子 $e^{iw}$ 或 $x^{-w}$ 的被积函数，上面衰减快、下面衰减慢）；而 `decay_sq` 只是一个最常用的便捷推论，如果审稿人建议泛化成任意指数 `r > 1` 或 `O(1/|t|)`（对水平边其实只要 `o(1)` 就够！），可以很快把 `decay_sq` 的水平边条件进一步放宽。
3. **Q：为什么 `hrect` 里写 `0 < T`，实际上任意实数 `T` 矩形定理都成立吧？**
   - 答：对！`0 < T` 甚至在 `hrect` 证明里都没用到（第 50 行是 `intro T _`），可以顺手删掉 `0 < T` 这个多余前提，让 `hrect` 对任意 `T : ℝ` 都成立——**如果审稿人指出这点，立刻接受并简化**！
4. **Q：第 115 行的 `integrable_of_continuous_decay_sq` 会不会太具体，Mathlib 里是不是可以用 `IsBigO` 写？**
   - 答：是的，可以用 `Integrable.of_isBigO` / `integrable_inv_one_add_sq` 写得更短；如果审稿人建议改写成 `IsBigO` 形式，按他们偏好改就行。
5. **Q：为什么去掉了 `[CompleteSpace E]`？**
   - 答：实测证明里完全用不到 `E` 的完备性（`integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn` 和 Bochner 积分在 Mathlib 里都不需要 `[CompleteSpace E]`，未完备时按约定返回 `0`），去掉它既更一般又消除 linter 警告。
