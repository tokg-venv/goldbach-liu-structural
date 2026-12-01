# Mathlib PR 候选文件（独立泛化版）

本目录收录了从本仓库 Lean 形式化中抽离、泛化、去除所有项目专有依赖后得到的 **5 个独立文件**（4 个主选 + 1 个次选）。
每个文件仅 `import Mathlib`，不含 `sorry` / `admit` / `axiom`，并在本仓库的 Lean 4.35.0 + Mathlib（`56a00585`）环境下独立通过类型检查。

> **重要提醒（提交 PR 前必读）**：
> 根据 Mathlib 官方贡献指南（`https://leanprover-community.github.io/contribute/index.html`），Mathlib **不禁止**使用 AI 辅助，但有严格要求：
> 1. **必须在 PR 描述中如实披露**使用了哪些 AI 工具及使用方式；大段由 LLM 生成的 PR 需贴 `LLM-generated` 标签（评论 `LLM-generated`）；
> 2. **GitHub 评论与 Zulip 讨论禁止使用 LLM 代写**，必须全部用自己的话；
> 3. **作者必须完全理解自己提交的每一行代码**并能独立回应审稿人的设计问题；未经人工审核的低质量 AI PR 会被直接关闭，屡次违规会被暂停/封禁 PR 与 Zulip 权限；
> 4. 提交到上游 `mathlib4` 前，还需在最新 `mathlib4` 主干上把 `import Mathlib` 拆成精确子模块 import，并跑一遍 Mathlib 的 `#lint` 与风格检查（如每行 ≤ 100 字符、module system 标记等）。

---

## 文件清单与目标位置

### 主选（优先度从高到低）

| 序号 | 文件 | 建议上游目标位置 | 核心定理 | 泛化改动说明 |
|---|---|---|---|---|
| 1 | `01_RiemannZetaEulerMaclaurin.lean` | `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`（或新文件 `RiemannZetaBounds.lean`） | `riemannZeta_eq_sub_mul_integral_fract`、`norm_riemannZeta_le_of_re_pos`、`norm_riemannZeta_strip_le` | 剥离 `PNprod`/`singularSeries`，保留纯 $\zeta$ 的 Euler–Maclaurin 延拓（$\Re s > 0, s \ne 1$）与右半平面 / 竖带线性模长界 |
| 2 | `02_VerticalContourShift.lean`（[逐行详解](GUIDE_02_VerticalContourShift.md)） | `Mathlib/Analysis/Complex/CauchyIntegral.lean` 或 `Mathlib/Analysis/MellinTransform.lean` | `Complex.verticalIntegral_eq_of_differentiableOn_strip`、`Complex.verticalIntegral_eq_of_decay_sq` | **已完成最小精确 import**；泛化为任意赋范复空间 `E`、任意闭竖带 `[a, b] ×ℂ ℝ`、无需 `[CompleteSpace E]` |
| 3 | `03_BetaIntegralHalfLine.lean`（[逐行详解](GUIDE_03_BetaIntegralHalfLine.md)） | `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean` | `Complex.norm_betaIntegral_le`、`Complex.betaIntegral_eq_integral_Ioi`、`Complex.betaIntegral_eq_integral_Ioi_scaled` | **已完成最小精确 import**；去掉多余的 `0 < u.re / v.re` 假设与项目包装，直接针对 `Complex.betaIntegral` 陈述 |
| 4 | `04_MellinIntegrationByParts.lean` | `Mathlib/Analysis/MellinTransform.lean` | `mellin_eq_interval_of_support_subset`、`mellin_eq_neg_div_mul_mellin_deriv`、`mellin_eq_mul_mellin_iteratedDeriv`、`norm_mellin_le_of_iteratedDeriv_bound` | 去掉写死的窗口 `(1/3, 2/3)` 与阶数 `6`，泛化为任意正区间 `(a, b) ⊂ (0, ∞)` 与任意阶 `k : ℕ`，改用 Mathlib 标准的 `iteratedDeriv` |

### 次选

| 序号 | 文件 | 建议上游目标位置 | 核心定理 | 说明 |
|---|---|---|---|---|
| 5 | `05_TwinPrimeConstant.lean` | `Mathlib/NumberTheory/TwinPrimeConstant.lean` | `twinPrimeConstant`、`multipliable_twinPrimeConstant`、`twinPrimeConstant_pos`、`twinPrimeConstant_le_one` | 完全独立；是否合入取决于 Mathlib 是否希望单独收录孪生素数常数或归入更一般的奇异级数框架 |

---

## 本地复验方式

在仓库根目录执行：

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean/paper
for f in ../../mathlib-prs/*.lean; do
  echo "Checking $f"
  lake env lean "$f"
done
```

预期结果：5 个文件均以退出码 `0` 通过，无 `sorry`，无报错。

## 提交给 `mathlib4` 前的最后检查清单

1. Fork `leanprover-community/mathlib4`，拉取最新 `master`（可能比本仓库锁定的 Mathlib 修订更新，少量引理名如 `push Not` / `ite_eq_left` 已按新规范预写好）。
2. 把每个文件的 `import Mathlib` 替换为最小精确 import（Mathlib CI 禁止在库文件里 `import Mathlib`）。
3. 核对行宽（≤ 100 字符）、文档注释、命名空间（如去掉 `01` 与 `04` 的临时包装命名空间，直接放到对应目标文件中）。
4. 每个主题单独开一个小 PR（不要把 5 个合在一个 PR 里），先发 #1 或 #2 试水效果最好。
5. 自己通读并理解每个引理的证明，在 PR 描述中按要求披露 AI 辅助情况并打上 `LLM-generated` 标签。
