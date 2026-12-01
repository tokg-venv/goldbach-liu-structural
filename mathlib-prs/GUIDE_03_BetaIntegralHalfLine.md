# `03_BetaIntegralHalfLine.lean` 逐行详解与审稿人问答手册

对应代码文件：[03_BetaIntegralHalfLine.lean](03_BetaIntegralHalfLine.lean)（共 153 行，已替换为最小精确 import，编译 0 报错 0 警告）。

---

## 一、先用一句话看懂整个文件在干嘛

Mathlib 里的复 Beta 函数定义为有限区间积分：
$$B(u, v) = \int_0^1 t^{u-1}(1-t)^{v-1}\,dt.$$
这个文件给它补了 **3 个经典、Mathlib 目前缺失的结果**，而且全部**不需要任何 $\Re u > 0, \Re v > 0$ 的额外前提**（因为 Bochner 积分在不收敛时两边按约定都等于 $0$）：

1. **`Complex.norm_betaIntegral_le`**（第 75–99 行）：复 Beta 函数的模长界
   $$|B(u, v)| \le \int_0^1 x^{\Re u - 1}(1-x)^{\Re v - 1}\,dx.$$
2. **`Complex.betaIntegral_eq_integral_Ioi_scaled`**（第 103–143 行）：带缩放参数 $r > 0$ 的半直线 Beta 积分
   $$\int_0^\infty x^{u-1}(r + x)^{-(u+v)}\,dx = r^{-v}\,B(u, v).$$
3. **`Complex.betaIntegral_eq_integral_Ioi`**（第 147–151 行）：$r = 1$ 的标准半直线 Beta 积分
   $$\int_0^\infty x^{u-1}(1 + x)^{-(u+v)}\,dx = B(u, v).$$

前半段（第 23–71 行）是 5 个非常短的私有辅助引理，用来做 Möbius 换元 $x = \dfrac{rt}{1-t}$。

---

## 二、逐行/逐块拆解

### 第 1–21 行：引入依赖与命名空间

| 行号 | 代码含义 | 为什么要这样写 |
|---|---|---|
| 1–2 | `import Mathlib.Analysis.SpecialFunctions.Gamma.Beta`<br>`import Mathlib.MeasureTheory.Function.JacobianOneDim` | 仅需 2 个精确子模块：`Beta` 定义了 `Complex.betaIntegral`；`JacobianOneDim` 提供一维换元公式 `integral_image_eq_integral_abs_deriv_smul`。 |
| 19–21 | `open MeasureTheory` + `namespace Complex` | 放进 `Complex` 命名空间，与目标文件 `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean` 中 `Complex.betaIntegral` 完全对齐。 |

---

### 第 23–67 行：Möbius 换元 $t \mapsto \dfrac{rt}{1-t}$ 的 4 个小引理

为什么用 $x = \dfrac{rt}{1-t}$？因为当 $t$ 从 $0$ 跑到 $1$ 时，$x$ 刚好从 $0$ 严格递增跑到 $+\infty$，把 $(0, \infty)$ 拉回到 Beta 函数的定义域 $(0, 1)$！

#### 1. `mobius_injOn`（第 23–29 行）：在 $(0,1)$ 上是单射
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 24 | `Set.InjOn (fun t => r * t / (1 - t)) (Set.Ioo 0 1)` | 要证对任意 $a, b \in (0, 1)$，若 $\frac{ra}{1-a} = \frac{rb}{1-b}$，则 $a = b$。 |
| 25–29 | `intro a ha b hb hab` → `field_simp` → `nlinarith` | 由 $a, b < 1$ 知 $1-a > 0, 1-b > 0$；`field_simp` 去分母变成 $ra(1-b) = rb(1-a)$，化简得 $r(a-b) = 0$，又 $r > 0$，所以 `nlinarith` 直接推出 $a = b$。 |

#### 2. `mobius_image_Ioo`（第 31–44 行）：$(0,1)$ 的像正好是 $(0, \infty)$
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 33–36 | 正向 `x ∈ 像 ⇒ x > 0` | 若 $x = rt/(1-t)$ 且 $t \in (0,1)$，分子 $rt > 0$、分母 $1-t > 0$，故 $x > 0$（`div_pos`）。 |
| 37–44 | 反向 `x > 0 ⇒ x ∈ 像` | 显式写出逆映射：$t = \dfrac{x}{r + x}$。因为 $x > 0, r > 0$，显然 $0 < \frac{x}{r+x} < 1$；再验算 $1 - \frac{x}{r+x} = \frac{r}{r+x}$，代入 $\frac{rt}{1-t}$ 约分即得 $x$。 |

#### 3. `hasDerivAt_mobius`（第 46–54 行）：求导 $\left(\frac{rt}{1-t}\right)' = \frac{r}{(1-t)^2}$
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 48–51 | `h1`, `h2` | 分子 $rt$ 的导数是 $r$，分母 $1-t$ 的导数是 $-1$。 |
| 52–54 | `convert h1.div h2 hne using 1; field_simp; ring` | 套商的求导法则 `HasDerivAt.div`，得到 $\frac{r(1-t) - rt(-1)}{(1-t)^2}$，用 `field_simp; ring` 化简成 $\frac{r}{(1-t)^2}$。 |

#### 4. `integral_Ioi_eq_mobius`（第 56–67 行）：半直线积分换元公式
$$\int_0^\infty g(x)\,dx = \int_0^1 \frac{r}{(1-t)^2}\,g\!\left(\frac{rt}{1-t}\right)dt.$$
| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 59–61 | `hderiv` | 在开区间 $(0,1)$ 上每点都有导数 $r/(1-t)^2$（把 `HasDerivAt` 转成区域内导数 `HasDerivWithinAt`）。 |
| 62–63 | `rw [← mobius_image_Ioo hr, integral_image_eq_integral_abs_deriv_smul ...]` | 先把积分区域 `Ioi 0` 改写成 `f '' Ioo 0 1`，再直接套一维换元公式：$\int_{f(S)} g = \int_S |f'(t)| \cdot g(f(t))$。 |
| 64–67 | 去掉绝对值 | 在 $(0,1)$ 上 $r/(1-t)^2 > 0$，所以 `abs_of_pos` 去掉绝对值符号，且实数标量乘 `•` 对 `ℂ` 定义上就是复数乘法 `((...) : ℂ) * ...`（所以最后 `rfl` 直接关闭）。 |

#### 5. `ofReal_cpow_eq_exp`（第 69–71 行）：正实数的复幂改写为指数
- 对 $q > 0$，$(q : \mathbb C)^w = \exp((\log q) \cdot w)$。把所有正实数的复幂统一转成 `exp`，乘法就全变成指数相加，省去一大堆复幂分支切割的麻烦。

---

### 第 73–99 行：定理 1 `Complex.norm_betaIntegral_le`

$$\left\|B(u, v)\right\| \le \int_0^1 x^{\Re u - 1}(1-x)^{\Re v - 1}\,dx.$$

| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 77 | `let K := fun x => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)` | 给被积函数起个名字并写死返回类型 `ℝ → ℂ`（防止 `norm_integral_le_integral_norm` 推导不出值域类型）。 |
| 78–79 | `have h := intervalIntegral.norm_integral_le_integral_norm ...` | 三角不等式积分版：$\|\int_0^1 K\| \le \int_0^1 \|K\|$。**注意**：Mathlib 这条定理对**任意**函数都成立（不要求可积），这也是为什么我们不需要假设 `0 < u.re` 和 `0 < v.re`！ |
| 80–81 | `refine le_trans h (le_of_eq ?_)` + `integral_congr_ae` | 只要证明 $\|K(x)\| = x^{\Re u - 1}(1-x)^{\Re v - 1}$ 在 $[0,1]$ 上**几乎处处**相等即可。 |
| 82–87 | `hne : ∀ᵐ x, x ∉ ({0, 1} : Set ℝ)` | 两点集 $\{0, 1\}$ 是有限集，勒贝格测度为 $0$，所以几乎处处 $x \ne 0$ 且 $x \ne 1$。 |
| 88–95 | 提取 `0 < x` 和 `0 < 1 - x` | 在区间 `Ioc 0 1`（即 $(0, 1]$）中避开端点 $1$，就得到 $0 < x$ 和 $0 < 1 - x$。 |
| 96–99 | 计算复幂的模长 | 对正实数 $x$ 和 $1-x$，用 `norm_cpow_eq_rpow_re_of_pos` 直接算出 $\|(x : \mathbb C)^{u-1}\| = x^{\Re u - 1}$ 和 $\|(1-x : \mathbb C)^{v-1}\| = (1-x)^{\Re v - 1}$。 |

---

### 第 101–143 行：定理 2 `Complex.betaIntegral_eq_integral_Ioi_scaled`

$$\int_0^\infty x^{u-1}(r + x)^{-(u+v)}\,dx = r^{-v}\,B(u, v) \qquad (r > 0).$$

| 行号 | 在做什么 | 详细解释 |
|---|---|---|
| 106 | `rw [integral_Ioi_eq_mobius hr]` | 一步把 $\int_0^\infty$ 换成 $\int_0^1$，带出 Jacobian 因子 $\frac{r}{(1-t)^2}$。 |
| 107–139 | `have hpt : ∀ t ∈ Ioo 0 1, ...` | 逐点恒等式：验证换元后的被积函数正好等于 $r^{-v} t^{u-1}(1-t)^{v-1}$。 |
| 113–116 | `ht0`, `h1`, `hx`, `hq` | 记下四个正数：$t > 0$，$1-t > 0$，$x = \frac{rt}{1-t} > 0$，$r + x = \frac{r}{1-t} > 0$。 |
| 117–122 | `hrx` | 代数化简 $r + \frac{rt}{1-t} = \frac{r}{1-t}$。 |
| 123–131 | `hJ` | 把 Jacobian 因子 $\frac{r}{(1-t)^2}$ 也写成 $\exp(\log r - 2\log(1-t))$。 |
| 132–139 | `rw [hJ, ofReal_cpow_eq_exp ..., Real.log_div ..., ← exp_add ...]; congr 1; push_cast; ring` | 把所有幂统一变成 `exp`，拆开 `log` 的商和积，合并成一个 `exp`，左右两边的指数做一下多项式化简（`ring`）就完全相等了！算一下指数：<br>• $\log r$ 的系数：$1 + (u-1) - (u+v) = -v$<br>• $\log t$ 的系数：$u - 1$<br>• $\log(1-t)$ 的系数：$-2 - (u-1) + (u+v) = v - 1$。 |
| 140–143 | `setIntegral_congr_fun` → `integral_const_mul` → `integral_Ioc_eq_integral_Ioo` → `intervalIntegral.integral_of_le` | 把常数 $r^{-v}$ 提到积分外面；把开区间 `(0, 1)` 积分改写成半开 `(0, 1]`（单点测度 0），再改写成区间积分 `∫ t in 0..1`，正好就是 `betaIntegral u v` 的定义！ |

---

### 第 145–151 行：定理 3 `Complex.betaIntegral_eq_integral_Ioi`

- 把定理 2 中的 $r$ 取为 $1$（`zero_lt_one`），因为 $1^{-v} = 1$，`simpa` 一行结束！

---

## 三、审稿人常见提问与应答参考（用你自己的话答）

1. **Q：为什么 `norm_betaIntegral_le` 和 `betaIntegral_eq_integral_Ioi` 都不需要假设 `0 < u.re` 和 `0 < v.re`？这样不会出错吗？**
   - 答：不会出错，而且这正是 Mathlib 的惯用风格（类似 `betaIntegral_symm` 和 `betaIntegral_scaled` 在 Mathlib 里也不加 `0 < u.re, 0 < v.re`）：
     - 在 `norm_betaIntegral_le` 里，Mathlib 的 `norm_integral_le_integral_norm` 对任意函数都成立（不可积时左边 Bochner 积分为 $0$，右边非负积分 $\ge 0$）；
     - 在 `betaIntegral_eq_integral_Ioi_scaled` 里，换元公式 `integral_image_eq_integral_abs_deriv_smul` 本身不要求可积性——因为是双射光滑换元，两边同时可积或同时不可积（同时等于 `0`）。
2. **Q：为什么不用 Mathlib 里给半直线准备的换元引理（比如 `integral_comp_..._Ioi`）？**
   - 答：那些引理通常要求映射是从 `Ioi` 到 `Ioi` 且在无穷远处趋于无穷，而 Möbius 映射 $t \mapsto rt/(1-t)$ 是把有界区间 $(0,1)$ 映到 $(0,\infty)$，所以用一般可测集合上的一维换元公式 `integral_image_eq_integral_abs_deriv_smul` 最直接。
3. **Q：`norm_betaIntegral_le` 的右边能不能直接写成 `(betaIntegral u.re v.re).re` 或 `Real.betaIntegral u.re v.re`？**
   - 答：看 Mathlib 审稿人偏好：如果他们希望直接写成 `(betaIntegral u.re v.re).re`（避免调用者再自己算一次积分），只要再补 3 行把实积分转成复积分的实部（用 `Complex.ofReal_cpow` 和 `integral_ofReal`）就能得到 `‖betaIntegral u v‖ ≤ (betaIntegral u.re v.re).re`，或者两条都留（这条作为更基础的一步）。
4. **Q：换元引理 `integral_Ioi_eq_mobius`（$x = rt/(1-t)$）本身也很通用，要不要公开（去掉 `private`）放到 `JacobianOneDim.lean`？**
   - 答：完全可以！如果审稿人觉得这个换元本身有用，把它去掉 `private`、把值域从 `ℂ` 泛化到任意复/实赋范空间 `E`（把 `((...) : ℂ) *` 改成 `•`），几行就能变成一个独立的好引理。
5. **Q：`betaIntegral_eq_integral_Ioi_scaled` 中把正实数幂转 `exp (log ·)` 那段（第 123–139 行）能不能更短？**
   - 答：可以用 `Complex.mul_cpow_ofReal_nonneg` / `Complex.div_cpow_ofReal_nonneg` 直接拆幂而不用 `exp`/`log`；目前用 `exp (log ·)` 的好处是完全不用分情况讨论分母非负或逐项合并，一次 `ring` 全搞定。如果审稿人喜欢 `cpow` 风格也可以轻松改写。
