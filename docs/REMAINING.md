# 剩余工作路线图

> 这份文件回答一个问题：**还剩什么，每一项缺的是什么数学**。不写"需要更多努力"，
> 而是写清每项的精确前置。

## 一、已完成（可核查）

| 项 | 证据 |
|---|---|
| Thm 7.1 区间算术 | `Certified.lean`，三个 $N$，余量 32.54%/13.92%/0.329% |
| Thm 5.1 Courant–Fischer | `Variational.lean` |
| 命题 3.5（$e^s$ 与 $e^{2s}$）| 论文 + `CountCoprime.lean` + `card_pairsUpTo_eq` + `count_asymptotic_error`，312 组暴力比对 |
| `grh-compact` | 9843 任务零错误；五条主定理公理审计见 `lean/grh-axioms.txt` |
| GRH 引入 | `lean/paper/src/GRHAvailable.lean`；论文新增 "Note on the formalisation" |
| $(S)$ 可攻击陈述 | `Critical.IsS_iff_le_tMax` + `docs/S-HYPOTHESIS.md` |
| Lemma 7.2 的 (7.4)(7.11)(7.10)(7.7) | `Beta5.lean`（37 条）|
| Lemma 7.2 的 **(7.8)** | `MellinPow19/31/35.lean` + `MellinBundle.lean`：`Htilde0_eq_contourRHS_complete`（仅论文模型假设）与 `Htilde0_eq_contourRHS_model`（一行假设的打包 API）|
| 9 黑箱中 3 个完整闭合 | Lemma 4.1、Lemma 5.2、Prop 3.2 |

## 二、Lemma 7.2 的 (7.8)：已完成（2026-11-30）

**状态**：✅ 完全形式化，且**不需要 Lemma 3.4**。

- 最终定理：`lean/paper/src/MellinPow35.lean`
  `Htilde0_eq_contourRHS_complete : Htilde0 (fun u => u^(-1/2) Φ u) w = contourRHS Φ σ w`，
  假设仅：`0 < σ`、`0 < Re w`、`2σ = Re w`、`σ < 1/2`、`Φ` 连续、支撑 ⊂ [1/3, 2/3]、前二阶导数有界。
- 打包 API：`lean/paper/src/MellinBundle.lean`
  `structure PhiModel` / `structure ModelHyp` / `Htilde0_eq_contourRHS_model`（一行假设）。
- 链条：`MellinPow11`–`17`（Mellin 反演、C̃0/J̃0 单轮廓形）→ `MellinPow19`（s ↔ w−s 对称 +
  `K_-` 合并）→ `MellinPow20/31`（实例化与重装配）→ `MellinPow21`–`34`（10 条背景假设全部兑现，
  含 (0,∞) 上的幂可积引理 `integrableOn_rpow_mul_add_rpow`）。
- 为什么不需要 Lemma 3.4：(7.8) 只需在固定轮廓 `Re s = σ`（`2σ = Re w`）上做 Mellin 反演 + Fubini；
  Lemma 3.4 的 (3.9) 是 (7.9)/(7.12) 做轮廓移动时用的。旧版本把 (7.8) 误判为依赖 Lemma 3.4，
  已在 Round 89 修正。
- 详细记录：`docs/PROGRESS.md` 的“（7.8）已作为定理证出（Rounds 41–82）”与
  “（7.8）完全形式化完成（Round 89）”两节。

## 三、Lemma 3.4：卡在零点计数

Lemma 3.4（GRH 之下）：

- (3.6) $Z_\chi(s)=\sum_\gamma\left(\frac1{s-i\gamma_\chi}-\frac1{3/2-i\gamma_\chi}\right)$
- (3.8) $g_\chi(s)=Z_\chi(s)+(2,\chi)-\frac{L'}L(\tfrac12+s)-\tfrac12[\tfrac{\Gamma'}\Gamma(\tfrac34+\tfrac s2)-\tfrac{\Gamma'}\Gamma(\tfrac32)]+e_\chi(\tfrac12+s)-e_\chi(2)$
- (3.9) $g_\chi(\sigma+it)\ll_I\log^2N\,(|t|+2)$

**缺的三样**：

1. **把 $L$ 的零点按虚部枚举并计数**（(3.6) 的求和）—— Mathlib 有 $L$ 函数，没有"零点按 $\gamma$ 排序求和"的机制
2. **$L'/L$ 与 $\Gamma'/\Gamma$ 的组合恒等式**（(3.8)）—— Mathlib 有 $\Gamma$ 的对数导数，没有 $L'/L$
3. **(3.9) 的 $\log^2N$ 增长界** —— 需要零点计数 $\sharp\{\gamma: |\gamma|\le T\}\ll\log N\cdot T\log T$

**结论**：Lemma 3.4 是**真·研究级**形式化，不是几轮能做掉的。

## 四、其余各项

| 项 | 精确前置 |
|---|---|
| Lemma 7.2 (7.9) | 七次分部积分 + Mellin 变换的衰减；依赖 $H_0$ 的 $C^6$ 光滑性（已有雏形）与 (3.9) |
| Lemma 7.2 (7.12) | 轮廓移动到 $\Re w=3/2$ + $S_N$ 在 $w=1$ 的简单极点；依赖 (7.8)(7.9) 与 Lemma 4.3 的延拓 |
| Prop 7.4 | **条带上的 Hardy 空间**（$H^2$）及其 Fourier–Laplace 表示；Mathlib 无条带 Hardy 空间 |
| Hexagon Thm 6.1 | 把 `quadMatrix`（算术侧）与算子二次型等同；527 行矩阵元恒等式 |
| 无条件化 | 等价于证明 Goldbach（在 GRH 之下），见 `docs/S-HYPOTHESIS.md` 第五节 |

## 五、如果要继续，最快的路径

(7.8) 已完成，新的排序：

1. **(7.9)**（H̃0 沿竖线的 6 次衰减）：七次分部积分；依赖 H0 的 C⁶ 光滑性与紧支撑（这两点已有雏形），
   **不需要 Lemma 3.4**。预计 5–10 轮。
2. **(7.12)**（轮廓移到 Re w = 3/2，S_N 在 w = 1 的简单极点）：依赖 (7.8)(7.9) 与 Lemma 4.3 的延拓，
   是本条路线上下一个真正的分析关口。
3. **Lemma 3.4**：仍是 (3.9) 及后续一切零点计数的前置，研究级（30–60 轮且把握低）。
4. Prop 7.4 / Hexagon Thm 6.1 / 无条件化：各自独立的大门（见上表）。
