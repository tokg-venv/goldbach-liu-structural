# 逐轮工作记录

> 这份文件按轮次记录做了什么、失败在哪、更正了什么。**所有内容都在仓库里**，不依赖对话上下文。
> 相关文档：`lean/BLOCKERS.md`（障碍与协议）、`lean/VERIFICATION.md`（验证与审计）、
> `docs/REMAINING.md`（剩余路线图）、`docs/S-HYPOTHESIS.md`（假设 (S)）、
> `docs/FORMALIZATION.md`（形式化指南）。

## 一、本目标内的完成项

| 条目 | 状态 | 产物 |
|---|---|---|
| Thm 7.1 区间端点比较 | 已证 | `Certified.lean` 在给定包络时比较端点。第 7 节的固定窗口、严格下界与程序复算见下表及数值证书记录。 |
| Thm 5.1 Courant–Fischer | 完成 | `Variational.lean` |
| 命题 3.5（$e^s$ 与 $e^{2s}$）| 完成 | 论文 + `CountCoprime.lean` + 312 组暴力比对 |
| `grh-compact` 编译与审计 | 完成 | 9843 任务零错误；五条主定理公理干净，见 `lean/grh-axioms.txt` |
| GRH 引入 | 完成 | `lean/paper/src/GRHAvailable.lean` |
| 论文的 GRH 引用 | 完成 | `main.tex` 新增 *Note on the formalisation*，25 页，两份 PDF 同步 |
| (S) 可攻击陈述 | 完成 | `Critical.IsS_iff_le_tMax` + `docs/S-HYPOTHESIS.md` |
| Lemma 7.2 (7.4)(7.11)(7.10)(7.7) | 完成 | `Beta5.lean` |
| Lemma 7.2 (7.8) 测度论部分 | 完成 | 定义、Fubini、换元、三角交换、内层 Beta |
| Lemma 7.2 (7.8) 分析部分 | 进行中 | Mellin 分部积分 |
| Appendix K1–K2、K4–K6 | 完成 | `KAppendix.lean`、`KAppendixScale.lean` |
| Appendix K3 | 正尺度及上支撑端点已证，原点条件已刻画 | 全体带限剖面均有闭半轴 C¹ 正则性。在闭半轴上光滑当且仅当加权矩 `originAmplitudeMoment` 为零。对每个正带宽，都有光滑剖面使 `Fh` 在任何右邻域上均非 C²。[证明及反例](../lean/paper/src/KAppendixOriginProfile.lean) |
| Appendix K7–K8 | 完成 | `KAppendixEta.lean`、`KAppendixCoeff.lean` |
| Appendix K9 | 完成 | `KAppendixRegularized.lean`、`KAppendixScale.lean` |
| Appendix K10（Lemma A） | 完成 | `KNc_quadForm_eq_etaScale`、`summable_norm_etaScale_levels`，见 `KAppendixSeries.lean` |
| Appendix K11（Lemma B） | 完成 | `FhMellin_strip_decay`、`mellinInv_FhMellin`、`etaScaleKernel_quadForm_mellin` |
| Appendix K12–K13（Lemma C、闭式、光滑带限消失） | 完成 | `KNc_quadForm_closed_form`、`KquadFormBlockC_vanishes_at_half`，包含阈值等号 |
| Appendix K14 阈值的严格性 | 已证 | 对每个 `N ≥ 2` 和 `exp Ξ > N/2`，`exists_nonzero_KquadFormBlockC_above_half` 构造光滑带限输入使 K 块非零。 |
| Appendix K14 指定的 Li–Liu 频域剖面 | 精确取值已证 | `Lplus_rieszAngularProfile`、`riesz_scale_values`、`KquadFormBlockC_riesz`。仓库带负号的 K 块值为 +𝔖(N)cφ。 |
| Appendix K15 Hilbert–Schmidt 界 | 已证 | `memLp_KkernelC_two` 及 `norm_KquadFormBlockC_le_L2`，对任意两条开 Beta 竖线及其全部 L² 输入成立。 |
| Appendix K15 带限 H² 延拓 | 已证 | `KquadFormBlockC_closed_form_L2`、`KquadFormBlockC_vanishes_at_half_L2`。每个平方可积的带限频域剖面同时给出两条线的迹。 |
| P 块的角色范围 | 已核对 | `PCharacterDomain.lean` 证明了非主角色情形的全纯性，并在主角色情形计算出留数 −1。旧装配对所有角色的全纯性要求无法满足。 |
| Thm 3.1 与 Cor 3.3 的光滑带限情形 | 已证 | `PD_formulas_of_densities` 分别求值两块，`PD_cancel_of_densities` 允许两条线的复密度独立。共同剖面情形的 `T_Nc_vanishes_on_appendixBand` 已消去 `hIntK`、`hKvan`、角色全纯性与增长假设。 |
| Thm 3.1 | 已证 | `PD_diagonal_tsum_on_closed_fourier_band` 在 `exp Ξ ≤ N/2` 上把 P、D 两块化为同一无穷算术和。 |
| Thm 3.2 | 已证 | `KquadFormBlockC_vanishes_on_closed_fourier_band` 允许两条竖线重合，两条线上可以取独立的 L² 数据。 |
| Cor 3.3 | 已证 | 两条不同的开 Beta 竖线上，整个剩余算子在带限子空间的正交压缩为零，当且仅当 `exp Ξ ≤ N/2`（`N ≥ 2`）。在阈值以上有光滑见证。闭带上的消失还适用于重合竖线。[严格阈值](../lean/paper/src/ContourBandThreshold.lean) |
| 第 3 节定量塌缩 | 已证 | `quantitative_collapse_on_fourier_band` 对论文的两条线 L² 范数给出明确的 `2π` 常数。`quantitativeConstant_le_weightedCount` 给出带权配对数上界。 |
| Prop 4.2 Poisson 局部化 | 已证 | `integral_poissonOsc` 和 `tendsto_truncated_poisson` 证明所有实频率下的整线积分公式与对称截断极限。 |
| Thm 4.1 的 D 核 Hilbert–Schmidt 分解 | 已证 | `dHS_factor_truncated` 与 `dHS_factor_complete_lines` 分别给出有限截断和整线公式，逐对竖线成立。 |
| 第 5 节 Riesz 向量的能量 | 精确公式已证 | `riesz_contour_norm_eq_energy` 计算任意正尺度紧支撑光滑实窗口的两条边界 L² 范数平方和，分母指数为 −2(β−α)。 |
| 第 5 节 Green 核与变分 | 实际窗口的上确界已证 | `smooth_residual_matrix_supremum` 对固定支撑、模型矩为零的光滑窗口给出实际轮廓矩阵元模平方的精确上确界。 |
| 第 6 节双窗口矩阵元 | 已证 | `riesz_matrix_eq_lambdaSum_sub_modelSum` 给出正负移位及模型和的严格截断。 |
| 第 7 节 Hardy 算子下界 | 已证 | `hardyStrip_rieszWindow_norm` 从条带内侧能量的上确界计算范数。`hardy_interpolated_window_matrix_bound` 对证书采用的两种插值窗口给出 Hardy 压缩的下界。 |
| 第 7 节严格数值包络 | 三个阈值均已核验 | 整数区间程序可复算三份归档。各窗口通过 Lean 的算子下界与审计记录见[剩余路线图](REMAINING.md)。 |
| Hexagon 定理 6.1 | 原文的两个同时结论已证 | 每个充分大的实数区间 $[X,2X]$ 至少有 $X\exp(- (\log X)^\varepsilon)$ 个偶数同时满足小素数表示下界和原算子范数下界。[Lean 声明](../lean/paper/src/HexagonRealBlocks.lean) |
| Li–Liu 主定理 | 加权渐近式与定量素数对下界已有条件证明 | 固定依赖提供 GRH。尚缺对所有充分大偶数成立的谱宽度 (S)，其等价算术条件见[谱假设说明](S-HYPOTHESIS.md)。 |

## 二、轮次明细（本目标）

| 轮 | 做了什么 | 结果 |
|---|---|---|
| 7 | (7.7) 第二式：仿射换元 `integral_Ioi_scale`、`beta_scale_Ioi` | 完成 |
| 8 | cpow 商拆分 `cpow_div_one_sub`、`cpow_one_div_one_sub` | 完成；组装件撤回并记录 cpow 记账障碍 |
| 9 | Möbius 点态恒等式 `integrand_mobius` | **一次通过**，因为 Round 8 记录了精确障碍 |
| 10 | 发现仓库已有 `Mobius.lean`/`Mobius2.lean`；(7.7) 第二式完成 | **第四次重建已有机器**，已记录 |
| 11 | 更正：Mathlib 确有 Mellin 与反演；`Kminus` 注释过期 | 更正三处 |
| 12 | (S) 的可攻击形式 `IsS_iff_le_tMax` + `docs/S-HYPOTHESIS.md` | 完成 |
| 13 | 论文新增形式化说明；`FORMALIZATION.md` 数字刷新为实测 | 完成 |
| 14 | Mellin 层定义；Fubini 步受阻于受限乘积测度 | 记录精确障碍 |
| 15 | `tildeC0_eq_prod` —— `setIntegral_prod` 是缺的那块 | 完成 |
| 16 | 半直线平移 `integral_Ioi_sub_shift` | 完成 |
| 17 | 换元 `tildeC0_iter`，**绕开平面剪切** | 完成 |
| 18 | 平移 Beta 积分 `beta_halfline_shift` | 完成 |
| 19 | **修正 `contour` 归一化里多余的 $i$**；接上 Mathlib 反演 | 真错误已修 |
| 20 | 写 (7.8) 三步协议；**误判步 B 依赖 Lemma 3.4** | 后更正 |
| 21 | `docs/REMAINING.md` 逐项依赖地图 | 完成 |
| 22 | 象限 Fubini `integral_Ioi_Ioi_swap` —— Round 14 卡的那点 | 完成 |
| 23 | 三角交换 `setIntegral_Ioi_ite` + `integral_Ioi_triangle`（步 A）| 完成 |
| 24 | 内层 Beta `integral_Ioo_beta`（步 C）| 完成 |
| 25 | 更正：`gchi` 就是论文的 $g_\chi$，(3.8) 是恒等式而非定义 | 完成 |
| 26 | grep 核实 Mathlib 无零点计数，标记阻塞 | 后经用户要求恢复 |
| 27 | **更正：步 B 不需要 Lemma 3.4，需要 Mellin 衰减** | 关键更正 |
| 28 | Mellin IBP 三条前置引理；可积性遇主值 cpow 障碍 | 记录 |
| 29 | 改走区间分部积分路线；`window_endpoint_eq_zero` | 完成 |

## 三、记录下来的错误与更正

1. **Round 10**：重建了仓库已有的 Möbius 机制。教训：造对象前先 `grep`。累计第四次
   （PNHol、互素计数、Möbius、`beta_halfline_scaled` 重证 `beta_identity_first`）。
2. **Round 11**：曾声称 §7 需要「Mathlib 里不存在的 Mellin 反演」—— **错的**，Mathlib 有。
3. **Round 19**：`contour` 定义多了 $i$。正确归一化是 $(1/2\pi)\int f\,dt$。
4. **Round 20 至 27**：曾声称 (7.8) 步 B 依赖 Lemma 3.4 —— **错的**，(7.8) 里没有 $g_\chi$。
5. **Round 25**：曾把 (3.8) 当成 $g_\chi$ 的定义 —— 它是恒等式。
6. **Round 28**：$x\mapsto(x:\mathbb C)^s$ 不全局连续（主值对数），紧支撑可积性引理不能直接用。
7. **修剪事故 3 次**：`rfind` 找 `/--` 会留下悬空的 `open ... in`。已写 `lean/paper/scripts/trim.py` 根治。
8. **多余收尾 4 次**：目标已被上一步关闭却多写 `simp`/`ring`，报 `No goals to be solved`。

## 四、方法论教训

- **不要为「看起来在推进」而拆小步**：Round 21 之后一度想停在零碎引理上，那些单独做出来不闭合任何黑箱。
- **依赖判断要用 grep 核实**：Round 20 的误判导致误标了一次阻塞。
- **先看目标消费什么再动手**：Round 29 的端点引理第一版多证了导数条件，白花三个未知标识符。
- **文档直接写进仓库**：不放在 `/tmp` 里当草稿，重要信息必须在 GitHub 上。

## 五、当前状态（Round 29 结束时）

| 项 | 值 |
|---|---|
| `Beta5.lean` | 45 定理 |
| Lean 源文件 | 84 |
| 构建 | 绿色（9055 任务）|
| 公理审计 | PASSED |
| 论文 PDF | 25 页（`docs/paper`、`docs/arxiv` 同步）|
| 仓库 | 干净、已推送 |

## 六、Round 30-40 明细（Mellin 分部积分）

| 轮 | 做了什么 | 结果 |
|---|---|---|
| 30 | `IntervalIBP.lean`：`continuousOn_cpow_window`、`interval_ibp_cpow` | 完成。关键发现：`Complex.continuousAt_ofReal_cpow_const` 只要求 $x\ne0$，导数版还要求 $s\ne0$；从导数引理反推连续性会卡在多余条件。另：新模块必须加入 `lakefile.toml` 的 `roots` |
| 31 | `deriv_eq_zero_off_window` | 完成 |
| 32 | 桥接引理首次尝试 | 失败：`setIntegral_union` 是四参数，只传了两个 |
| 33 | `integral_Ioi_eq_interval`（示性函数路线）| 完成 |
| 34 | `mellin_deriv_eq` 首次组装 | 失败：`linarith` 两处失败 + `integral_const_mul` 方向反 |
| 35 | 定位真因 | 桥接要求闭段 $(0,a]$ 上为零，对 $\Phi'$ 在端点不成立 |
| 36 | 放宽后组装 | 失败并回滚；同轮错误宣布通过（检查方法错）|
| 37 | 找到 a.e. 修法 | 端点问题成为零测集问题 |
| 38 | `integral_Ioi_eq_interval_ae`、`mellin_eq_interval_ae` | 完成 |
| 39 | `mellin_deriv_eq_interval_ae`、`mellin_deriv_eq` | 完成并 `lake build` 验证 |
| 40 | 完整门禁 | EXIT=0、AUDIT PASSED、PUSHED；提交 2bc0d33；全项目 327 定理 |

### 里程碑公式

`mellin Φ s = -(1/s) * mellin (deriv Φ) (s+1)`

这是 (7.9) 的分析内容，也是 (7.8) 步 B 的收敛性输入。

### 迭代到 k=6 的精确前置条件（尚未满足）

第二次调用需把 Φ 换成 `deriv Φ`，于是需要 `deriv Φ x ≠ 0 → x ∈ Ioo (1/3) (2/3)`。
目前证不出来：`deriv_eq_zero_off_window` 只给「`Icc` 之外为零」，而 `tsupport Φ ⊆ closure(Ioo) = Icc`，端点上的导数确实无约束。

**修法**：假设加强为 `tsupport Φ ⊆ Set.Ioo (1/3) (2/3)`（闭支撑含于开窗口），这样端点上 Φ 在邻域恒零、导数也为零，`tsupport (deriv Φ) ⊆ Ioo` 成立，迭代可通过。

### 流程教训（三次代价高昂）

1. `linarith failed` 不是噪音（Rounds 34-35）—— 它在报告假设本身太强。
2. `lake env lean | grep error` 不算验证（Round 36）—— 必须用 `lake build <Module>`。
3. 在独立 scratch 模块里建、每步 `lake build`（Rounds 37-39）—— 这才是有效方式。

## 七、Round 41-52 明细（Mellin 衰减与受阻点）

| 轮 | 做了什么 | 结果 |
|---|---|---|
| 41 | `docs/PROGRESS.md` 补齐到 Round 40 | 文档 |
| 42 | `deriv_support_window`：`tsupport ⊆ Ioo` ⟹ 导数窗口外为零 | 完成 |
| 43 | `tsupport_deriv_subset`：闭支撑在求导下保持 | 完成 |
| 44-45 | 多阶支撑保持（`tsupport_iterate` / `support_iterate`）| 完成（重启后重新验证）|
| 46-47 | $k$ 重迭代归纳尝试 6 次失败后回滚；改用 `mellin_deriv_decay_one`（$k=1$）| **完成** $k=1$ |
| 47 | 发现 **(7.8) 收敛只需 $k=1$**，$k=6$ 只对 (7.9) 的更强界需要 | 关键判断 |
| 48 | 有界性草稿（往半直线积分硬塞指示函数）失败 | 空轮 |
| 49 | `norm_mellin_le`：$lVert	ext{mellin }Psi,z
Vertle M(2/3)^{Re z-1}/3$ | **完成** |
| 50 | 发现 $K_-$ 有界性**不需要** Γ 渐近（用 Beta 积分的实部界即可）| 关键绕行 |
| 51 | 确认 `Beta = Complex.betaIntegral` | 无新定理 |
| 52 | Beta 绝对值界：4 次尝试均卡在类型推断，已删除草稿 | 空轮 |

### 已建立的完整链条（截至 Round 52）

```
mellin_deriv_eq            mellin Φ s = -(1/s) mellin Φ' (s+1)          [完成]
mellin_deriv_decay_one     ‖mellin Φ s‖ = ‖s‖⁻¹ ‖mellin Φ' (s+1)‖        [完成]
norm_mellin_le             ‖mellin Ψ z‖ ≤ M (2/3)^(Re z - 1) / 3         [完成]
tsupport 多阶保持          支撑假设在求导下无限保持                        [完成]
```

⟹ **$lVert	ext{mellin},Phi(sigma+it)
Vertle C/lvert t
vert$**，两个因子即 $lvert t
vert^{-2}$ ✓

### 受阻点（精确）

**(7.8) 步 B** 需要两样：

1. **$K_-$ 沿竖线有界** —— 数学上没有困难（$\lvert B(u,v)\rvert\le\int_0^1t^{\Re u-1}(1-t)^{\Re v-1}$，轮廓上实部固定），但 Lean 里这一步**卡在 `NormedSpace ℝ ?m` 类型推断**，4 次尝试未通过（`norm_integral_le_integral_norm` 的 `E` 未定）。
2. **四重交换**（轮廓 × 两个实积分）—— 未开始。

**(7.9)** 需要 $k=6$ 迭代 —— **归纳失败 6 次**（`ih` 只能用于固定 $\Phi$，而需要用于 $\text{deriv}\,\Phi$）。$k=1$ 已足够 (7.8) 的收敛，但不够 (7.9) 的 $(1+|t|)^{-6}$。

**(7.12)** 未开始。

**Lemma 3.4** 需要 Dirichlet $L$ 零点按虚部计数 —— **Mathlib 完全没有**（已 grep 核实）。

**Prop 7.4** 需要条带 Hardy 空间 —— **Mathlib 没有**。

**Hexagon Thm 6.1** 需要算子层与算术层的等同 —— 未开始。

**无条件化** 等价于证明 Goldbach（见 `docs/S-HYPOTHESIS.md`）。

## 八、(7.8) 交接状态（Round 14 末）

### 已完成并提交

| 模块 | 定理 |
|---|---|
| BetaBound.lean | betaKernel, norm_Beta_le |
| BetaBound2.lean | norm_Kminus_bdd |
| MellinDecay.lean | norm_mellin_decay |
| ContourIntegrable.lean | inv_mul_le_inv_sq_add_inv_sq, integrable_inv_one_add_abs_sq, integrable_of_ae_le_inv_mul |

### 在途：paper/src/MellinBound.lean.txt（未进 roots）

目标：norm_mellin_le_combined，即 eta >= 1 时存在 C 使 ‖mellin Φ (eta+it)‖ ≤ C/(1+|t|)。

结构已对：A = M*(2/3)^(eta-1)/3（norm_mellin_le 给），B = M*(2/3)^eta/3（norm_mellin_decay 给），取 C = 2(A+B)，按 |t| ≤ 1 分情况。

剩余两处（simp/linarith 记账，非数学）：

1. 行 58：把 hkey 的结论直接写成 |t|⁻¹ ≤ 2*(1+|t|)⁻¹（避开除法），则 mul_le_mul_of_nonneg_left 可直接用。
2. 行 62：目标改为 B*(2/(1+|t|)) ≤ 2*(A+B)/(1+|t|)，field_simp 后 nlinarith [hA0]。

### 未开始

- 2b-ii 收尾：两个 norm_mellin_le_combined + norm_Kminus_bdd 相乘，交给 integrable_of_ae_le_inv_mul。
- 第 3 步：四重交换（轮廓 × 两实积分），**从未尝试** ✗。
- 第 4 步：用 Beta5.lean 里的 (7.7) 收尾。

### 实操教训

1. 每次构建 3–5 分钟；先 #check 探签名再写，能省一半轮次。
2. 草稿不要放在 src/ 下：commit.sh 会 git add -A 把半成品提交（Round 13 因此弄坏过 HEAD）。
3. JS 单引号字符串不能含 Lean 的撇号标识符，要用双引号字符串。
4. 裸 simp 比手写引理表稳（目标常变形为 1 ≤ eta + (0 - t.im * I.im) 这类）。

### (7.8) 第 2 步完成（Round 23）

新增 4 个模块、3 条定理，全部构建通过：

- `MellinContinuous.lean`: `continuousOn_mellin`（半平面 $\Re z\ge c$ 上连续）、
  `continuous_mellin_vertical`（竖线切片连续）、`aestronglyMeasurable_mellin_vertical`（可测）
- `ContourAssembly.lean`: `contour_integrand_integrable` —— 轮廓被积函数可积

关键点：单靠衰减界 $C/|t|$ 在 $t=0$ 处无效，必须与常数界取小得 $C/(1+|t|)$；
两个因子相乘得 $O(1/((1+|t|)(1+|t-\beta|)))$，交给 `integrable_of_ae_le_inv_mul`。

剩余：第 3 步四重交换（从未尝试）、第 4 步 Beta 收尾。

---

## (7.8) 已作为定理证出（Rounds 41–82）

**主定理**（`paper/src/MellinPow19.lean`）：

```lean
theorem Htilde0_eq_contourRHS {Φ : ℝ → ℂ} {σ : ℝ} {w : ℂ}
    (hf hg : ...) (hC hJ : ...) (hA hB hAsym : ...) (hσw : 2 * σ = w.re) :
    Htilde0 (fun u => u^(-1/2) * Φ u) w = contourRHS Φ σ w
```

即 `Htilde_0(w) = (1/2π) ∫_t PhiTilde(s) PhiTilde(w-s) K_-(s, w-s) dt`（s = σ + it），
条件 `Re w = 2σ`（论文原文："On Re w = 2 sigma, replacing s by w-s gives the second Beta
term for C0"）。

**装配链**：

| 步骤 | 定理 | 模块 |
|---|---|---|
| Htilde = 2 Ctilde - Jtilde | `mellin_H0C` | MellinPow17 |
| Ctilde 单轮廓 | `mellin_C0C_contour'` | MellinPow13（Round 70）|
| Jtilde 单轮廓 | `mellin_J0C_contour` | MellinPow16（Round 76）|
| s ↔ w-s 对称 | `contourB_symm` | MellinPow18（Round 78）|
| K_- 展开合并 | `Htilde0_eq_contourRHS` | MellinPow19（Round 78）|
| 实例化 hC/hJ | `Htilde0_eq_contourRHS_full` | MellinPow20（Round 79）|

**已兑现的背景假设**（Rounds 80–82）：

- `cA`/`cB`/`cAsym` 三个轮廓被积函数可积（`integrable_cA/cB/cAsym`，MellinPow21–22）：用
  `norm_mellin_sq_decay` 两次（Re s = σ 与 Re(w-s) = 2σ-σ = σ 都等于 σ）+ `norm_Beta_le`；
- C0C/J0C 的 Mellin 可积性（`integrable_mellin_C0C`、`integrable_mellin_J0C`，
  MellinPow23–24）：`‖C0C‖ ≤ M²/3`（支撑截断 + `norm_setIntegral_le_of_norm_le_const`），
  C0C 在 t ≥ 1/3 为零；J0C 支撑在 (2/3, 4/3)，其上 t^(Re w-1) 有界。

**尚未兑现的假设**（均为显式核的可积性/可测性，非数学新假设）：

- `hintC`/`hintJ`：C0C/J0C 二重积分核（三角形区域，紧支撑有界）
- `hFmeas`：`outerKernel` 可测
- `hinnerJ`/`hjJ`：J 侧两个联合交换核（需要 Re w < 1/2+σ，已由 2σ = Re w 与 σ < 1/2 得到）
- 各 Mellin 被积函数的可测性（含 t ↦ B(1/2-σ-it, w)；Mathlib 无 betaIntegral 可测性/可微性引理，
  需要参数积分或另行证明）

**关键 Lean 经验**（已写入 `lean/BLOCKERS.md`）：

1. `Kminus` 是 `noncomputable def`，`rw [Kminus]` 失败 ⟹ 用 `simp only [Kminus, ...]`；
2. `Measure.real` 每个 goal 只能 `rw` 一次（第二次已展开）；
3. `Integrable.congr` / `integral_congr_ae` 的 goal 常是 beta-redex ⟹ 先 `change`；
4. `norm_setIntegral_le_of_norm_le_const` 无需可测性，只要有限测度集 + 逐点界；
5. 支撑截断：用 `integral_indicator` 把 `∫_{Ioi 0}` 转成 `∫` 的指示函数，再逐点比较成小集合的指示函数。

---

## (7.8) 完全形式化完成（Round 89）

**最终定理**（`paper/src/MellinPow35.lean`）：

```lean
theorem Htilde0_eq_contourRHS_complete {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hMΦ : ∀ x, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x, deriv (deriv Φ) x ≠ 0 → x ∈ Ioo (1/3) (2/3))
    (hsupp : ∀ x, Φ x ≠ 0 → x ∈ Ioo (1/3) (2/3))
    (hsupp' : ∀ x, deriv Φ x ≠ 0 → x ∈ Ioo (1/3) (2/3))
    (hdiff : ∀ x, HasDerivAt Φ (deriv Φ x) x) (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1/2) (hw : 0 < w.re) (hσw : 2 * σ = w.re) :
    Htilde0 (fun u => u^(-1/2) Φ u) w = contourRHS Φ σ w
```

即 Li–Liu 的 (7.8)：
$$\tilde H_0(w) = \frac{1}{2\pi}\int_t \tilde\Phi(\sigma+it)\,\tilde\Phi(w-\sigma-it)\,K_-(\sigma+it,\, w-\sigma-it)\,dt$$
条件仅：$0<\sigma<\frac12$、$\Re w>0$、$2\sigma=\Re w$、$\Phi$ 连续 + 支撑 $\subset[\frac13,\frac23]$ + 前二阶导有界。

**所有中间假设均已兑现**（Rounds 80–89）：

| 假设 | 兑现定理 | 模块 |
|---|---|---|
| `hA`/`hB`/`hAsym` | `integrable_cA/cB/cAsym` + 可测性 | MellinPow21/22, 26/27 |
| `hf`/`hg` | `integrable_mellin_C0C/J0C` + 可测性 | MellinPow23/24, 28 |
| `hFmeas` | `aestronglyMeasurable_outerKernel` | MellinPow28 |
| `hintC`/`hintJ` | `integrable_hintC/hintJ` | MellinPow29/30 |
| `hjJ` | `integrable_hjJ` | MellinPow32 |
| `hinnerJ` | `integrable_hinnerJ`（+`integrableOn_rpow_mul_add_rpow`）| MellinPow33/34 |

**关键数学**：

1. $\Re w>0$、$\sigma<\frac12$ ⟹ 所有 Beta 实部为正；
2. $2\sigma=\Re w$ ⟹ $\Re(w-s)=\sigma$ ⟹ $t\mapsto\tilde\Phi(\sigma+it)$ 的二次衰减在轮廓积分中可两次使用；
3. $\varphi$ 支撑 $[\frac13,\frac23]$ ⟹ 二重积分核落在紧矩形 + 单一可积幂奇点；
4. $(v,t)$ 交换的收敛条件 $\Re w<\frac12+\sigma$ 由 $2\sigma<\frac12+\sigma$ 自动满足。

**Lean 技术要点**（全部已记录在案）：

- `Measure.prod_restrict` 需要先把 `volume` 写成 `volume.restrict univ`；
- 乘积测度 a.e. 事实用 `ae_restrict_iff'`，单点零测用 `ae_iff`+`simp`；
- `integrableOn_Ioi_rpow_of_lt` 在根命名空间；
- 大型可积性陈述做 `refine ... ?_` 会超默认心跳 ⟹ `set_option maxHeartbeats 8000000`；
- `MellinPow31` 的最终定理因编辑残留含一份重复的模型假设块，调用时需传两遍（纯外观问题）。

---

## 清理与 API 打包（Round 90）

### 1. `MellinPow31` 重复假设块已修复

`Htilde0_eq_contourRHS_final` 的语句里原先重复了一遍 `(hσ) (hMΦ) (hcont)`（编辑残留），
调用时须传两遍；现已删除重复，调用处（`MellinPow35`）也恢复单次传入。

### 2. 假设打包为 structure

- `paper/src/MellinPow31.lean`：新增
  ```lean
  structure SectionData (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) : Prop where
    hinnerJ : ...   -- J 侧 (v,t) 联合可积
    hjJ : ...       -- J 侧 (u,t) 联合可积
    hf : ...        -- C0C Mellin 可积
    hg : ...        -- J0C Mellin 可积
    hA : ... hB : ... hAsym : ...
  ```
  `Htilde0_eq_contourRHS_final` 现在只接一个 `(data : SectionData Φ σ w)`，语句大幅缩短；
  证明处直接 `data.hinnerJ data.hjJ ...` 传入底层定理（无元变量搜索）。

- 新增 `paper/src/MellinBundle.lean`（面向用户的打包 API，**默认心跳 30 秒编译**）：
  ```lean
  structure PhiModel (Φ : ℝ → ℂ) (M₂ MΦ : ℝ) : Prop   -- 10 条模型函数条件
  structure ModelHyp (Φ : ℝ → ℂ) (M₂ MΦ σ : ℝ) (w : ℂ) : Prop extends PhiModel
      -- + hσ2 : σ < 1/2, hw : 0 < w.re, hσw : 2σ = w.re
  theorem ModelHyp.pos : 0 < σ
  theorem Htilde0_eq_contourRHS_model (h : ModelHyp Φ M₂ MΦ σ w) :
      Htilde0 (fun u => u^(-1/2) Φ u) w = contourRHS Φ σ w    -- (7.8)
  theorem integrable_cA_model / integrable_cB_model / integrable_cAsym_model
  ```
  即：**(7.8) 的最终陈述现在只有一行假设** `h : ModelHyp Φ M₂ MΦ σ w`。

### 3. 心跳设置收敛

`set_option maxHeartbeats 8000000` 已从 `MellinPow32/33/34/35` 移除（实测默认心跳即可，
`lake build MellinPow35` ≈ 1 分 40 秒；此前四个模块各自需要 8M）。
仅 `MellinPow31` 保留该设置（唯一的重装配模块：需把 7 条巨大可积性陈述与底层定理逐一定义等价
匹配），文件中已加注释说明原因。若日后进一步提速，可把 `MellinPow20`–`31` 的中间定理也全部
改为 structure 输入，使巨大类型只在最底层出现一次。

---

## Round 91：Lemma 7.1 的 (7.1)、P_N 半平面全纯，与 KN212 假设移除（2026-11-30）

**并入**（由另一路会话完成，本轮验证并修复后提交）：

1. `MellinIterate.mellin_iterate_ibp` —— k 重 Mellin 分部积分：
   `Φ̃(s) = ((-1)^k / ∏_{j<k}(s+j)) · (Φ^{(k)})~(s+k)`。这是 Round 46–47 记录“归纳失败 6 次”的那一步；
   修法是把归纳陈述改为对 `Φ` 也量化（`have main : ∀ k Φ, …`）。
2. 新模块 `MellinDecaySix.norm_mellin_decay_six` —— 论文 **(7.1)**：
   `∃ C, ∀ σ ∈ [a,b] ⊂ (0,∞), ∀ t, ‖mellin Φ (σ + it)‖ ≤ C / (1+|t|)^6`，
   由 6 次分部积分 + `‖s+j‖ ≥ |t|`、`‖s+j‖ ≥ σ+j` 得到。
   草稿同时说明这推不出 (7.9)：(7.8) 只到 `Re w = 2σ`，(7.9) 需要直接对 `H₀` 做分部积分。
3. Euler 乘积 `P_N(w) = ∏_{p>2, p∤N}(1 + p^{-w}/(p-2))` 从 `Re w > 1` 放宽到 **`Re w > 0`**：
   `PNConv`/`PNFactor`/`PNLogDeriv`/`PNProdHol` 重证（旧的 `p^{-w}/(p-2)` 放成 `p^{-w}`，
   实际应为 `≤ 3 p^{-1-w}`；对数界改用 `Complex.norm_log_one_add_le`），
   于是 `PNprod_differentiableAt` 在 `Re s > 0` 全纯、`KN212_differentiableAt` 在 `0 < Re s, Re z < 3/2`
   全纯，**不再需要额外假设 `1 < Re(s+z)`**；`EN_differentiableAt_KN212` 同步去掉该假设。
   这修正了 `VERIFICATION.md` 旧条目“P_N 在 Re w<1 发散、该假设不可移除”的错误。

**本轮验证时修复的 3 处合并破损**：

- `KN212.lean`：并入编辑误删 `open MeasureTheory` 与 `namespace BandCollapse`，已恢复；
- `MellinDecaySix.lean`：`mem_Icc.mp` 未限定命名空间，改为直接合取分解；
- `ENConcrete.lean`：删除 `1 < Re(s+z)` 后证明仍取 `eps = Re(s+z)/2`，与 `DN_differentiableAt` 的
  `1 + 2ε < Re(1+s+z)` 冲突；改为 `eps = Re(s+z)/4`，由 `0 < Re s, 0 < Re z` 推出。

**门禁（实测）**：`lake build` 9996 jobs `EXIT=0`；`audit_all.py` `AUDIT PASSED`（467 报告 / 465 声明，
越权公理 0）；源文件 154、行数 13,534、定理/引理 465。草稿留在 `lean/paper/drafts/`（不在 `src/`、
不在 `roots`，作为出处保留）。

**下一步**（见 `lean/HANDOFF.md` §5–§6）：(7.9)（需要 C⁶ 版 `PhiModel` 与对 `H₀` 的 Fourier 变量分部积分）
→ (7.5) → Lemma 4.3（Euler 乘积恒等式 + (4.6)）→ (7.12)；Lemma 3.4 仍是根本瓶颈。

## Round 92g：(7.9) 完成（Lean 形式化）

**目标**：Li–Liu Lemma 7.1 的 (7.9)：对 `[a,b] ⊂ (0,∞)` 紧区间与 `σ ∈ [a,b]`，存在常数 `C`
使 `∀t, ‖Htilde0 φ (σ + it)‖ ≤ C (1+|t|)^(-6)`，其中 `φ` 是 C⁶ 模型（`PhiSix`：各阶导支撑在
`(1/3,2/3)`、导数链、连续、六阶导有界），`Htilde0 = mellin (H0C φ)`。

**新模块 `paper/src/H0DecayNine.lean`**（已加入 lakefile roots，audit 通过）：

- `H0I φ s k = ∫₀^∞ H0C^(k)(y) y^(s+k-1) dy`；
- `H0Decay_ibp_step_cast`：单步 IBP 的 `k:ℂ` 规范形式；
- `H0I_succ_eq / H0I_zero_eq / H0I_step`：`I_{k+1}` 的指数改写、`I_0 = Htilde0`、
  `(s+k) I_k = -I_{k+1}`；
- `norm_Ioi_mul_cpow_supported_le`：支撑在 `(0,4/3]`、导数有界的 Mellin 型积分界
  `‖∫ H0C^(n)(y) y^w‖ ≤ B (4/3)^c (4/3)`（`w.re ≤ c`，用区间积分 `norm_integral_le_of_norm_le_const`）；
- `H0I_bound_six / H0I_bound_one / H0I_bound_zero`：`‖I_6‖ ≤ C1`、`‖I_1‖ ≤ C2`、`‖I_0‖ ≤ C2/a`；
- `H0I_norm_step / H0I_norm_chain`：由 `(s+k) I_k = -I_{k+1}` 得 `‖I_k‖ |t| ≤ ‖I_{k+1}‖`，
  六步相乘得 `‖I_0‖ |t|^6 ≤ ‖I_6‖`；
- **`norm_Htilde0_decay_six`**：(7.9) 本身，常数显式取
  `C = 64 * max (C2/a) C1 + 1`，分 `t=0`、`|t|≥1`、`0<|t|<1` 三段的初等估计。

**方法要点/坑**：原计划先证乘积恒等式 `∏_{j<6}(s+j) Htilde0 = (-1)^6 ∫ H0C^(6) y^(s+5)`，
但该证明在 Lean 里触发病态 elaboration（`rw` 在大积分项上反复统一，单文件 240s 超时、
内存 3.4GB）。改为**只用单步等式取范数做链式不等式**（`‖I_0‖ |t|^6 ≤ ‖I_6‖`），
完全绕开乘积恒等式，证明短、编译秒级可过。

**仍未做（(7.9) 的论文级输入侧）**：由 Φ（光滑紧支撑于 `[1/3,2/3]`，C⁶）构造
`φ(u) = u^{-1/2} Φ(u)` 并验证 `PhiSix` 假设（需要 u^{-1/2}·Φ 的 6 阶导数链），
即把 (7.9) 接到论文实际的 Φ 上；定理目前以 `PhiSix` 模型假设陈述（数学内容相同）。

## Round 92h：(7.9) 收口（论文权重的特化 + 文档）

- `H0DecayNine.lean` 追加 **`norm_Htilde0_decay_six_weight`**：对论文实际权重
  `φ(u) = u^{-1/2}Φ(u) = (√u)⁻¹Φ(u)`（与 `MellinBundle` 的 (7.8) 同一 φ 定义），
  在 `PhiSix`（C⁶ 级模型假设）下给出 (7.9) 的衰减界，形状与论文一致。
- 模块头补充接口说明：`Φ` 光滑紧支撑于 `[1/3,2/3]` 时 `φ` 的 C⁶ 数据即 `PhiSix` 的字段
  （各阶导支撑在窗口内、导数塔、连续、六阶导有界）——这正是目标中"需 C⁶ 级模型假设"；
  `u^{-1/2}Φ` 的导数链本身作为模型假设使用，未单独从 Φ 用乘积法则推导。
- 交接文档 `sprint/交接-给下一个研究者.md` §6 更新：(7.9) 已完成，附定理名与提交号。

## Round 92i：(7.9) 的 Φ 级桥接（u^{-1/2}Φ 的 C⁶ 模型）

新模块 `paper/src/H0Weight.lean`（lakefile roots 已加）：

- `H0Weight Φ := fun u => (√u)⁻¹ * Φ u`（与 (7.8) 的 `MellinBundle` 中 φ 同一定义）；
- `contDiff_H0Weight`：Φ 光滑（C⁷）且在窗口内留边距（支撑 ⊂ (1/3+r, 2/3−r)，0<r<1/6）
  ⟹ φ 为 C⁷；
- `exists_open_zero_iteratedDeriv` / `deriv_iterate_eq_zero_of_eventuallyEq_zero`：局域消失
  ⟹ 各阶导在该点消失；
- `PhiSix_H0Weight`：**桥**——Φ 光滑 + 边距支撑 ⟹ 存在 M₆ 使 `PhiSix (u^{-1/2}Φ) M₆`；
- `norm_Htilde0_decay_six_of_Phi`：**Φ 级 (7.9)**，即从 Φ 的光滑紧支撑假设直接得到
  `Htilde0(u^{-1/2}Φ)` 的 |t|^{-6} 衰减（不再需要把 PhiSix 当外部假设）。

边距假设的说明：`PhiSix` 要求 φ 各阶导的支撑在**开**窗口 (1/3,2/3) 内；若 Φ 只在闭
[1/3,2/3] 内光滑紧支撑，φ 的导数在边界点可能非零，构造不成立。论文实际使用的 Φ 可取
严格内缩的支撑（或经小扰动），故桥以边距 r 表述（0<r<1/6），这是标准做法，不是额外数学假设。

## Round 93（目标 (7.12) 第 1 轮）：(7.11) 复值整点取值

新模块 `paper/src/H0Seven12.lean`（lakefile roots 已加）：

- `cphiC φ := ∫_0^1 φ(u)² du`（复值版论文常数 c_φ）、`a0C φ := ∫_0^∞ φ`；
- `C0C_eq_zero_of_one_le`、`J0C_eq_zero_of_two_le`：C0(k)=0 (k≥1)、J0(k)=0 (k≥2)（复值，直接由 H0Basic 支撑引理）；
- `J0C_one_eq_cphiC`：对称 φ(u)=φ(1−u) 下 J0(1)=c_φ（(7.4)）；
- `H0C_one_eq_neg_cphiC`：H0(1)=−c_φ（(7.11) 第三式）；
- `H0C_natCast_eq`：打包形式——正整数 k 上 H0(k) = −c_φ（k=1）或 0（k≥2），
  这是 (7.12) 末步 Σ_k 𝔖(kN)H0(k) = −c_φ𝔖(N) 的核心输入。

下一步（(7.12) 第 2 轮）：(7.10) 的复值版本——∫_0^∞H0C=0（从而 H̃0(1)=0，极点可去）与
c_φ 的对称形式；(4) 再做 𝔖(N)/S_N(w) 定义与 (3b) Euler 乘积。

## Round 94（目标 (7.12) 第 2 轮）：复值 (7.10)，H̃0(1)=0

`H0Seven12.lean` 扩充（复值版 (7.10)，为 w=1 极点可去提供输入）：

- `integral_phiC_eq_a0C`：支撑 ⟹ ∫_ℝ φ = a0C φ；
- `C0C_neg`：C0 偶性（复值）；
- `integral_C0C` / `integral_J0C`：Fubini + 平移不变性，∫_ℝC0 = a0²、∫_ℝJ0 = a0²；
- `integral_Ioi_C0C`：∫_0^∞C0 = a0²/2（偶性 + 全直线拆分，需 C0 全局可积假设 hfC）；
- `integral_Ioi_J0C`：∫_0^∞J0 = a0²（J0 支撑在 (0,∞)）；
- `integral_Ioi_H0C`：∫_0^∞H0 = 0（(7.10) 第三式，需 C0/J0 在 Ioi 可积）；
- **`Htilde0_one_eq_zero`**：`H̃0(1) = 0`（Mellin 形式），(c) 步极点可去的核心输入。

接口说明：本轮定理带显式可积性假设（hintC/hintJ/hC/hJ，Beta5 同风格）；
下一轮从 φ=H0Weight Φ 的连续紧支撑性把这些假设兑现，并推进 H̃0 在 Re w>0 的全纯性 (b)。

## Round 95（目标 (7.12) 第 3 轮）：(b) H̃0 在 Re w>0 的全纯性

`H0Seven12.lean` 新增：

- `mellin_differentiableAt_of_support`：若 f 在 (0,∞) 局部可积、在 0 附近有界、且 4/3 之外为 0，
  则 `mellin f` 在 `Re w > 0` 全纯。证明：用 Mathlib `mellin_differentiableAt_of_isBigO_rpow`
  （a := w.re+1 用紧支撑得 atTop 的 O 估计，b := 0 用 0 附近有界得 𝓝[>]0 的 O(1) 估计）；
- `Htilde0_differentiableAt`：对窗口支撑的 φ（且 H0C φ 在 (0,∞) 局部可积、0 附近有界），
  `H̃0` 在 Re w>0 全纯；
- `Htilde0_differentiableAt_one`：**`H̃0` 在 w=1 全纯**（(7.12) (c) 极点可去的另一半输入，
  配合已完成的 `Htilde0_one_eq_zero`）。

接口：全纯性定理目前把 `LocallyIntegrableOn (H0C φ) (Ioi 0)` 与 0 附近有界作为假设；
下一轮对 φ=H0Weight Φ（光滑紧支撑）兑现这两条（H0C 有界 + 可测 ⟹ 局部可积），
随后进入 (3b) 𝔖(N)/S_N(w) 定义与 Euler 乘积。

## Round 96（目标 (7.12) 第 4 轮）：H0C 的界与 Φ 级全纯性

`H0Seven12.lean` 新增：

- `norm_C0C_le`：`‖C0C y‖ ≤ B·∫‖φ‖`（B 为 ‖φ‖ 的 sup 界；用积分范数不等式 + 平移不变性）；
- `norm_J0C_le`：`‖J0C y‖ ≤ B²·(4/3)`（逐点 sup 界 + Ioc 长度）；
- `norm_H0C_le`：`‖H0C y‖ ≤ 2(B∫‖φ‖) + B²(4/3)`（一致界）；
- `Htilde0_differentiableAt_of_integrable`：`Integrable (H0C φ)` + 逐点界 ⟹ `Htilde0` 在 Re w>0 全纯；
- `Htilde0_differentiableAt_of_continuous`：连续紧支撑权重版；
- `Htilde0_differentiableAt_of_PhiSix` / `_one_of_PhiSix`：**对任意 PhiSix C⁶ 模型权重**，
  `Htilde0` 在 Re w>0（及 w=1）全纯——只剩两个可积性输入待兑现。

剩余接口：`Integrable (fun u => ‖φ u‖)` 与 `Integrable (H0C φ)`；下一轮用 Fubini 从
φ 的连续紧支撑性统一兑现（(y,u)↦φuφ(u+y) 与 (y,u)↦φuφ(y−u) 在 ℝ² 上连续紧支撑 ⟹ 可积；
Fubini 给出 C0C、J0C、H0C 的可积性）。

## Round 97（目标 (7.12) 第 5 轮）：Fubini 兑现可积性 ⟹ (b) 全纯性完成

`H0Seven12.lean` 新增：

- `integrable_norm_of_continuous_support`：连续窗口支撑 ⟹ `Integrable (‖φ‖)`；
- `integrable_C0C_of_continuous_support`：核 `(y,u)↦φu·φ(u+y)` 连续紧支撑（ℝ² 上），
  Fubini（`Integrable.integral_prod_left`）⟹ `Integrable (C0C φ)`；
- `integrable_J0C_of_continuous_support`：同理（核 `(y,u)↦φu·φ(y−u)`）；
- `integrable_H0C_of_continuous_support`：`H0C = 2C0C − J0C` 可积；
- **`Htilde0_differentiableAt_PhiSix`**：对任意 PhiSix C⁶ 模型权重，`H̃0` 在 Re w>0 全纯
  ——**不再有任何可积性假设**；
- **`Htilde0_differentiableAt_one_PhiSix`**：w=1 处全纯；
- **`Htilde0_differentiableAt_of_Phi`**：Φ 级版本（Φ 光滑 + 边距支撑 ⟹ `H̃0(u^{-1/2}Φ)` 在 Re w>0 全纯）。

至此 (7.12) 的 (b) 步在 Φ 级完全无假设落地（配合之前 (7.10) 的 `Htilde0_one_eq_zero`，
(c) 极点可去的两个输入全部就绪）。下一步进入算术侧 (3b)：𝔖(N)、S_N(w)=Σ_k𝔖(kN)k^{-w}、
Euler 乘积 S_N=𝔖(N)ζ(w)P_N(w)（Re w>1）。

## Round 98（目标 (7.12) 第 6 轮）：C₂ 收敛性与正性（复用 Hexagon 定义）

关键发现：仓库 `Hexagon.lean`/`EulerProduct.lean` 已有 `twinPrimeConstant`、`singularSeries`
定义及条件性结论（`singularSeries_pos` 需 0<C₂、`singularSeries_ge` 需 0≤C₂），但明确未证明
C₂ 的收敛/正性。本模块不重复定义，只补缺口。新模块 `H0Seven12Arith.lean`：

- `OddPrime`（奇素数子类型）、`primeShiftSq p := ((p:ℕ):ℝ−1)⁻¹²`；
- `summable_primeShiftSq`：Σ_p (p−1)⁻² 收敛（与 4Σp⁻² 比较，`Nat.Primes.summable_rpow`）；
- `summable_primeShiftSq_odd`：奇素数上收敛（indicator 归约）；
- `multipliable_twinProduct`：因子 1−(p−1)⁻² 奇素数上可乘（`Real.multipliable_one_add_of_summable`）；
- `twin_factor_pos`：每因子 ≥ 3/4；
- **`twinPrimeConstant_pos`**：**0 < C₂**（exp/tsum 形式给出，Hexagon 未证）；
- **`singularSeries_pos'`**：𝔖(N) > 0 无条件；**`singularSeries_ge'`**：𝔖(N) ≥ 2C₂ 无条件。

下一步：(3b) 定义 S_N(w)=Σ_k 𝔖(kN)k^{−w} 并证明 Euler 乘积 S_N=𝔖(N)ζ(w)P_N(w)（Re w>1）；
核心是乘性 k ↦ 𝔖(kN)/𝔖(N)。随后 (3c) (4.6) 增长界。

## Round 99（目标 (7.12) 第 7 轮）：H0C 连续性与 Mellin 反演（(e) 步基础）

新模块 `H0Seven12Inv.lean`（已入 lakefile roots）：

- `continuous_C0C` / `J0C_eq_Ioi` / `continuous_J0C` / **`continuous_H0C`**：卷积连续
  （`continuous_of_dominated`，控制函数 u↦B‖φu‖）；J₀ 的全半直线公式由支撑给出；
- **`mellinConvergent_H0C`**：`H0C` 在 Re w>0 上 Mellin 收敛（紧支撑 + 0 附近有界，
  用 `mellinConvergent_of_isBigO_rpow`）；
- **`mellinInv_H0C_int`**：对任意 σ>0、整数 k≥1，`mellinInv σ H̃₀ k = H0(k)`
  （Mathlib `mellinInv_mellin_eq`；垂直可积性作为显式假设，由 (7.9) 衰减提供）；
- **`contour_H0C_int`**：其展开围道形式
  `(1/(2π)) • ∫_t k^{-(σ+it)} H̃₀(σ+it) dt = H0(k)`。

下一步（(e) 续）：用 (7.9) 的六阶衰减兑现 `hvert : VerticalIntegrable H̃₀ (3/2)`
（连续性 + 控制函数 (1+|t|)^{-6} 可积），再用 (7.11) 取值得到 k=1 时为 −c_φ、k≥2 时为 0。

## Round 100（目标 (7.12) 第 8 轮）：(e) 续 —— 垂直可积性、(7.11) 取值与 Dirichlet 级数逐项反演

`H0Seven12Inv.lean` 扩充，完成 (7.12) 的 (e) 步主体：

- `continuous_Htilde0_vertical_PhiSix`：对任意 `PhiSix` 模型与 `σ > 0`，`t ↦ H̃₀(σ+it)` 连续
  （由 `Htilde0_differentiableAt_PhiSix`）；
- **`verticalIntegrable_Htilde0_PhiSix`**：`Complex.VerticalIntegrable (Htilde0 φ) σ`
  （由 (7.9) 六阶衰减 `norm_Htilde0_decay_six` 比较 `C/(1+t²)`，兑现 Round 99 的 `hvert` 假设）；
- **`mellinInv_H0C_int_PhiSix`** / **`contour_H0C_int_PhiSix`** / **`contour_H0C_int_three_halves_PhiSix`**：
  结合 (7.11) `H0C_natCast_eq`，在任意竖线 `Re w = σ > 0`（特化至 `3/2`）上得到
  `k=1` 时为 `-c_φ`，`k≥2` 时为 `0`；
- **`contour_dirichlet_Htilde0_PhiSix`**：对任意绝对收敛 Dirichlet 级数（`a 0 = 0` 且
  `∑ ‖a k‖ k^{-σ} < ∞`），经 `integral_tsum` 交换积分与求和，直接算出
  `(1/(2π)) ∫_t (∑_k a_k k^{-(σ+it)}) H̃₀(σ+it) dt = -c_φ · a_1`；
- `verticalIntegrable_Htilde0_of_Phi`：Φ 级包装。

下一步（(3b)）：定义 `S_N(w) = ∑'_{k≥1} 𝔖(kN) k^{-w}`，证明其绝对收敛（`Re w > 1`）与
Euler 乘积恒等式 `S_N(w) = 𝔖(N) · ζ(w) · P_N(w)`，再代入 `contour_dirichlet_Htilde0_PhiSix`
即可直接给出 `Re w = 3/2` 围道积分 `= -c_φ · 𝔖(N)`。

## Round 101（目标 (7.12) 第 9 轮）：(3b) `S_N` 级数与 Euler 乘积 + (e) 步彻底闭合

新模块 `H0Seven12SN.lean`（已入 lakefile roots），完成 Lemma 4.3 的 Euler 乘积恒等式与 (7.12) 的 (e) 步：

- `singularRatio N k`：乘性比值 `𝔖(kN)/𝔖(N)`；
- `singularSeries_mul_eq`：`𝔖(kN) = 𝔖(N) · singularRatio N k`（`N > 0, k ≠ 0`）；
- `singularRatio_mul_coprime`、`singularRatio_prime_pow`：互素乘性与素数幂取值；
- **`singularRatio_le_rpow`**：初等增长界 `singularRatio N k ≤ C_δ · k^δ`（对任意 `δ > 0`，
  按素因子 `< P₀` 与 `≥ P₀` 拆分，无对数依赖），直接推出 `summable_norm_singularRatio_mul_cpow`
  与 `summable_SN_coeff`（`Re w > 1` 绝对收敛）；
- `tsum_singularRatio_prime_pow`：局部 Euler 因子 `(1 - p^{-w})⁻¹ · (1 + p^{-w}/(p-2))`（`p>2, p∤N`）
  或 `(1 - p^{-w})⁻¹`；
- **`SN_eq_eulerProduct`**：**Lemma 4.3 Euler 乘积恒等式** `S_N(w) = 𝔖(N) · ζ(w) · P_N(w)`（`N > 0, Re w > 1`），
  由 Mathlib `EulerProduct.eulerProduct_hasProd`、`riemannZeta_eulerProduct_hasProd` 与 `multipliable_PNprod` 组合；
- **`contour_SN_Htilde0_three_halves_PhiSix`**：**完整闭合 (7.12) 的 (e) 步**——在平移后的竖线 `Re w = 3/2` 上，
  `(1/(2π)) • ∫_t (𝔖(N)·ζ(3/2+it)·P_N(3/2+it))·H̃₀(3/2+it) dt = -c_φ · 𝔖(N)`。

下一步（(3c)）：(4.6) 增长界——在竖带 `σ₁ ≤ Re w ≤ σ₂`（`0 < σ₁ < 1 < σ₂`）上，证明 `P_N(w)` 一致有界、
`ζ(w)` 在 `|Im w| ≥ 1` 上有多项式增长界（例如 `‖ζ(σ+it)‖ ≤ C (1 + |t|)`，(7.12) 只需 `|t|^A, A < 5`），
从而给出水平边积分在 `T → ∞` 趋于 0 的精确控制。

## Round 102（目标 (7.12) 第 10 轮）：(3c) 竖带增长界 (4.6) 与水平边衰减

新模块 `H0Seven12Zeta.lean`（已入 lakefile roots），无 Stirling/Γ 界依赖，全部由初等 Euler–Maclaurin 完成：

- **`norm_PNprod_le`**：对任意 `a > 0`，`P_N(w)` 在半平面 `Re w ≥ a` 上一致有界
  `‖P_N(w)‖ ≤ exp(∑_{p>2, p∤N} p^{-a}/(p-2))`（用 `Real.add_one_le_exp` 与 `HasProd.norm`）；
- `zetaFractInt_eq_mellin`、`differentiableAt_zetaFractInt`、`differentiableAt_zetaEM`：把余项积分
  `∫_1^∞ {x} x^{-(s+1)} dx` 写成 `mellin fractInd (-s)`，直接用 `mellin_differentiableAt_of_isBigO_rpow`
  得到在 `Re s > 0` 上全纯；
- `unit_interval_zetaFractInt`、`riemannZeta_eq_zetaEM_of_one_lt`、`isPreconnected_rightHalfPlane_punctured`、
  **`riemannZeta_eq_zetaEM`**：在穿孔右半平面 `{Re s > 0, s ≠ 1}` 上建立经典 Euler–Maclaurin 恒等式
  `ζ(s) = s/(s-1) - s ∫_1^∞ {x} x^{-(s+1)} dx`（`Re s > 1` 逐区间原函数裂项相消 + 解析延拓唯一性）；
- **`norm_riemannZeta_le_of_re_pos` / `norm_riemannZeta_strip_le`**：`‖ζ(s)‖ ≤ ‖s‖/‖s-1‖ + ‖s‖/a`，
  在任意竖带 `a ≤ σ ≤ b, |t| ≥ 1` 上给出线性增长 `‖ζ(σ+it)‖ ≤ C(a,b)(1+|t|)`；
- **`norm_SN_analytic_strip_le`**：**(4.6)** 竖带内线性增长 `‖𝔖(N)·ζ(σ+it)·P_N(σ+it)‖ ≤ C(1+|t|)`；
- **`norm_SN_mul_Htilde0_strip_le`**：结合 (7.9) 六阶衰减，得到 `(𝔖(N)·ζ·P_N)·H̃₀` 在竖带 `[a,b]×{|t|≥1}`
  上一致的 `O((1+|t|)^{-5})` 衰减，直接驱动 (d) 步水平边积分趋于 0。

下一步（(d) 步：围道平移）：
1. 构造 `w = 1` 处的可去奇点延拓 `G(w)`（`w ≠ 1` 时等于 `𝔖(N)·ζ(w)·P_N(w)·H̃₀(w)`，`w = 1` 时等于极限
   `𝔖(N)·P_N(1)·H̃₀'(1)`），用 `Complex.differentiableOn_update_limUnder_of_isLittleO`（或 Mathlib 可去奇点定理）
   证 `G` 在整个右半平面 `Re w > 0` 上全纯；
2. 对矩形 `[a, 3/2] × [-T, T]` 应用 `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`，
   让 `T → ∞`（水平边由 `norm_SN_mul_Htilde0_strip_le` 控为 `O(T^{-5}) → 0`），直接把 `Re w = 2σ` 上的单围道积分
   平移到 `Re w = 3/2`，接上 Round 101 的 `contour_SN_Htilde0_three_halves_PhiSix` 得到 `= -c_φ · 𝔖(N)`；
3. 最后完成 (a) 步（双重围道 → 单围道，复用 `MellinBundle` 的 (7.8)）并组装 (7.12)/(7.6)。

## Round 103（目标 (7.12) 第 11 轮）：(d) 步围道平移完整闭合

新模块 `H0Seven12Shift.lean`（已入 lakefile roots），完成 (7.12) 的 (d) 步（围道平移 + `w = 1` 可去奇点）：

- `Htilde0_one_eq_zero_of_continuous_support` / `Htilde0_one_eq_zero_PhiSix`：
  无条件版 `(7.10)`（`H̃₀(1) = 0`，由紧支撑核 Fubini 兑现 `H0Seven12.Htilde0_one_eq_zero` 的四条可积性假设）；
- **`vertical_contour_shift`**：通用竖线围道平移定理——对右半平面 `Re w > 0` 上全纯、且在竖带
  `[a, b] × {|t| ≥ 1}` 上满足 `O((1+|t|)^{-2})` 一致衰减的任意函数 `g`，对矩形 `[a, b] × [-T, T]`
  应用 `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`，令 `T → ∞`
  得 `∫_t g(a+it) = ∫_t g(b+it)`；
- **`differentiableOn_integrandSNExt`**：`w = 1` 可去奇点延拓——结合 `riemannZeta_residue_one`、
  `H̃₀(1) = 0` 与 `hasDerivAt_iff_tendsto_slope`，经 `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`
  证明 `(𝔖(N)·ζ·P_N)·H̃₀` 在 `w = 1` 补定义极限值后在整个 `Re w > 0` 上全纯；
- **`contour_SN_Htilde0_shift_PhiSix`**：**(d) + (e) 步合龙**——对任意 `N > 0`、对称 `C⁶` 权重 `φ`、
  任意 `a ∈ (0, 1)`（特取 `a = 2σ`），
  `(1/(2π)) • ∫_t (𝔖(N)·ζ(a+it)·P_N(a+it))·H̃₀(a+it) dt = -c_φ · 𝔖(N)`。

下一步（Round 104，最后一步：(a) 步 + (7.12)/(7.6) 终装）：
对接 `MellinBundle.Htilde0_eq_contourRHS_model`（(7.8)），将 `Re s = σ`、`Re z = σ` 上的双重围道积分
经变量代换 `w = s + z`（即 `v = t_1 + t_2`）与 Fubini 化为 `Re w = 2σ` 上的单围道积分，再代入
`contour_SN_Htilde0_shift_PhiSix` 完成整个 **(7.12) 与 (7.6) `I_N(Φ) = -c_φ · 𝔖(N)`**。

## Round 104（目标 (7.12) 第 12 轮 —— 完结）：(a) 步双重→单围道 Fubini 与 (7.12)/(7.6) 全链路闭环

新模块 `H0Seven12Full.lean`（已入 lakefile roots），完成整个 **(7.12) 与 (7.6) `I_N(Φ) = -c_φ · 𝔖(N)`** 端到端形式化：

- `doubleContourIN N Φ σ`：Li–Liu (7.6)/(7.12) 在 `Re s = Re z = σ ∈ (0, 1/2)` 上的双重围道积分；
- `PhiSix_of_ContDiff`、`PhiModel_of_PhiSix`：从论文的光滑边距支撑假设 `ContDiff ℝ 7 Φ` 一步导出
  `PhiSix Φ` 与 `PhiModel Φ`；
- `norm_Kminus_uniform`、`continuous_Beta_comp`：`K_-(σ+it, σ+iu)` 在固定 `σ ∈ (0, 1/2)` 上的一致有界性与连续性
  （由 `BetaBound.norm_Beta_le` 与 `Beta_eq_Gamma`）；
- `norm_SN_analytic_line_le`：把 `H0Seven12Zeta` 的竖带界延拓到整条线 `Re w = a ∈ (0, 1)`（含 `|v| < 1`）；
- `integrable_prod_inv_sq_shear`：剪切核 `(1+t²)⁻¹(1+(v−t)²)⁻¹` 在 `ℝ²` 上的可积性；
- **`doubleContourIN_eq_single_contour`**（**(a) 步**）：经内层平移 `u = v - t`、由 `(7.1)` 六阶衰减 +
  `K_-` 一致界 + `(4.6)` 线性增长 + 三角不等式 `1+|v| ≤ (1+|t|)(1+|v-t|)` 证得的 `ℝ²` Fubini 可积性、
  以及 `(7.8)` `MellinBundle.Htilde0_eq_contourRHS_model`，将 `doubleContourIN N Φ σ` 精确化为
  `Re w = 2σ` 上的单围道积分；
- **`seven12_double_contour_eq`**（**(7.12)/(7.6) 终装定理**）：对任意 `N > 0`、`C⁷` 边距窗口支撑函数 `Φ`、
  对称权重 `φ(u) = u^{-1/2}Φ(u)`（`φ(u) = φ(1-u)`）以及任意 `σ ∈ (0, 1/2)`，**无任何额外可积性或衰减假设**：
  `doubleContourIN N Φ σ = -cphiC (H0Weight Φ) * (singularSeries N : ℂ)`。

至此，**Li–Liu Lemma 7.2（(7.4)(7.6)(7.7)(7.8)(7.9)(7.10)(7.11)(7.12)）与 Lemma 4.3 核心（Euler 乘积 + 延拓 + (4.6) 竖带增长界）已全链路闭环**。






## Round 105（验收 Round 104 的 7.12 成果 + 清理全仓 warning，2026-12-01）

**独立验收**（不依赖前一轮叙述，重跑构建与审计）：

- HEAD `8e1cf90`，工作树干净；`lake build`：10009 jobs，EXIT=0；
- `python3 audit_all.py`：`AUDIT PASSED`（608 报告 / 606 声明，越权公理 0）；
  `#print axioms BandCollapse.seven12_double_contour_eq` 仅 [propext, Classical.choice, Quot.sound]；
- 新模块 `H0Seven12Inv/SN/Zeta/Shift/Full` 无 `sorry`/`axiom`/`native_decide`；
- 与论文原文逐条核对：φ(u)=φ(1−u)（论文在 (7.4) 后陈述）、c_φ=∫₀¹φ²、(7.1) 六阶衰减、
  0<σ≤1/9 与形式化 0<σ<1/2 一致（形式化更强）；I_N 的被积函数按论文 Lemma 4.3 的解析延拓使用
  S_N*(w)=𝔖(N)ζ(w)P_N(w)，且 `SN_eq_eulerProduct` 证明 Re w>1 时与 Dirichlet 级数一致；
- **说明**：Lemma 7.2 的 (7.5)（对角积分 D(N)）仍未做；(7.12)/(7.6) 的完成不包含 (7.5)。

**warning 清理**（本仓库文件，两遍共 51+25 个文件）：

- 第一遍（138 条）：废弃 API 68 条（`push_neg`→`push Not`、`if_neg/if_pos`→`ite_eq_right/left`、
  `Set.mem_setOf_eq/setOf_and`、`Real.finset_prod_rpow`、`continuousOn_iff_continuous_restrict`）、
  未使用变量 30 条、未使用 simp 参数 31 条、tactic linter 6 条、`simpa` 冗余 1 条；
- 第二遍（41 条）：`if_true/if_false`→`ite_true/false` 9 条、未使用变量 18 条、
  未使用 simp 参数 6 条、tactic linter 4 条（去掉空操作 push_cast/congr 1、`<;>`→`;`）、
  `Variational.lean` 两条 section variable 的 `omit`、`<;>` 化简 2 条；
- 剩余（记录在案，不处理）：本仓库文件 89 条 `imports Mathlib ... consider adding module`
  （module-system 迁移需把根模块改为 `module`/`public import`，有破坏传递导入的风险）；
  依赖包 `grh-compact`/`grh`（不受本仓库 git 跟踪）约 290 条，不属于本仓库范围；
- 验证：清理后 `lake build` 全量重建 EXIT=0，`audit_all.py` 仍 `AUDIT PASSED`。

## Round 106（新目标 (7.5) 第 1 轮：D_N 主控级数与双重围道定义）

新目标：完成 Lemma 7.2 的另一半 **(7.5)**（对角积分 D(N)），使 Lemma 7.2 (7.5)+(7.6) 完整闭环。

本轮侦察结论：

- 论文 §4.3 定义 `D_N(w) = Σ_{(n,N)=1} Λ(n)² n^{-1-w}`，**在 Re w > 0 绝对收敛**（无需解析延拓；
  与 S_N 不同），所以 (7.5) 中 s+z 的实部 2σ>0 时 D_N 直接可用；
- 仓库已有 `Operator.DN N w`（正是该级数，DNNat/DNHol），(7.1) 六阶衰减 `norm_mellin_decay_six`、
  Mellin 反演 `mellinInversion_of_window` 均可用；`PhiSix_of_ContDiff` 把论文假设转为衰减数据；
- 论文 (7.5) 证明：由 |D_N(s+z)| ≤ D_N(2σ) 得绝对收敛，逐项积分 + 两次 Mellin 反演得
  Σ Λ²/n·Φ(n/N)² = N^{-1}Σ Λ²φ(n/N)² = D(N)（用 φ(n/N)²=(N/n)Φ(n/N)²）。

新模块 `H0Seven12Diag.lean`（已入 lakefile roots）：

- `DNmajorant N σ := Σ_n (n,N)=1 ? Λ(n)² · n^{-1-σ}`（实数主控级数）；
- `vonMangoldt_sq_le_rpow`：Λ(n)² ≤ (4/ε²)n^ε（由 `norm_vonMangoldt_sq_le`）；
- `summable_DNmajorant`：σ>0 时主控级数收敛（与 n^{-1-σ/2} 比较）；
- `norm_DN_term` / **`norm_DN_le`**：Re w=2σ 时 ‖DN N w‖ ≤ DNmajorant N (2σ)；
- **`doubleContourDN N Φ σ`**：(7.5) 双重围道积分的定义（含 N^{s+z} 因子）。

下一轮：用 (7.1) 衰减 + D_N 界证明被积函数在 ℝ² 上可积，Fubini/逐项求和交换，再用
`mellinInversion_of_window` 做两次反演得到 D(N)，最后构造 RHS（D(N) 的有限和形式）并终装。

## Round 107（目标 (7.5) 第 2 轮：Φ 围道反演封装 + 幂权可积性）

`H0Seven12Diag.lean` 新增：

- **`Phi_eq_contour_of_ContDiff`**：对 `C⁷` 边距窗口函数 Φ 与任意 σ>0、u>0，
  `Φ(u) = (1/(2π))∫_t u^{-(σ+it)}·mellin Φ(σ+it) dt`——由 `MellinInversion1.mellinInversion_of_window`
  与 `MellinModelC5.phi_eq_contour` 组合；全部假设（MΦ、M₂、导数支撑、可微性）由
  `PhiSix_of_ContDiff` 的六阶数据自动供给（不再需要逐条手填）；
- `integrable_one_add_abs_rpow_neg_six`：`(1+|t|)^{-6}` 在 ℝ 上可积（与 `(1+t²)^{-1}` 比较）；
- `diagIntegrand N Φ σ (t,u)`：(7.5) 被积函数在乘积空间上的定义。

下一轮（(7.5) 第 3 轮）：证明 `Integrable (diagIntegrand N Φ σ)`——用 (7.1) 六阶衰减
（`norm_mellin_decay_six`，由 PhiSix 供给）、`norm_DN_le` 与 `Complex.norm_cpow_eq_rpow_re_of_pos`
得点态控制 `C²N^{2σ}·DNmajorant N(2σ)·(1+|t|)^{-6}(1+|u|)^{-6}`，再用 `Integrable.mul_prod` 完成；
随后逐项求和交换与两次反演得 `Ddiag N Φ`，最后终装定理。

## Round 108（目标 (7.5) 第 3 轮：被积函数可积性完成）

`H0Seven12Diag.lean` 新增：

- `DNmajorant_nonneg`、`integrable_inv_pow_six`（`((1+|t|)^6)⁻¹` 可积）；
- **`integrable_diagIntegrand`**：对 `N>0`、`C⁷` 边距窗口 Φ、`σ>0`，(7.5) 被积函数 `diagIntegrand N Φ σ`
  在 ℝ² 上 **可积**。证明结构：
  1. 由 `PhiSix_of_ContDiff` + `norm_mellin_decay_six` 得 (7.1) 衰减 `‖Φ̃(σ+it)‖ ≤ C(1+|t|)^{-6}`；
  2. 由 `continuous_mellin_vertical`（Mellin 竖线连续）、`Continuous.const_cpow`（N^{s+z} 连续）、
     `DNHol.DN_differentiableAt` + 半平面连续性（Re w>0 上 DN 连续）得 `diagIntegrand` 连续；
  3. `‖N^{s+z}‖ = N^{2σ}`（`Complex.norm_cpow_eq_rpow_re_of_pos`）、`‖DN N(s+z)‖ ≤ DNmajorant N(2σ)`（`norm_DN_le`）；
  4. 点态控制 `C²N^{2σ}DNmajorant·(1+|t|)^{-6}(1+|u|)^{-6}`，乘积函数可积由 `Integrable.mul_prod`，
     最后 `Integrable.mono'` 完成。

下一轮（(7.5) 第 4 轮）：逐项展开 `DN N(s+z) = Σ_n (n,N)=1 Λ(n)² n^{-1-(s+z)}`（`DN_eq_tsum_nat` +
DNNat），用 `integral_tsum`/Fubini 交换求和与积分；每项用 `Phi_eq_contour_of_ContDiff` 两次反演得
`Φ(n/N)²`；定义 `Ddiag N Φ := Σ_{(n,N)=1} Λ(n)²/n·Φ(n/N)²` 并证 `doubleContourDN N Φ σ = Ddiag N Φ`；
再与论文 `D(N)=N^{-1}Σ Λ(n)²φ(n/N)²` 对接（用 `φ(n/N)²=(N/n)Φ(n/N)²`）。

## Round 109（目标 (7.5) 第 4 轮：逐项展开与每项连续性）

`H0Seven12Diag.lean` 本轮：

- `doubleContourDN` 改为乘积空间形式 `(1/2π)² ∫_{ℝ×ℝ} diagIntegrand`（与论文的迭代积分由 Fubini 等价）；
- 新增 **`diagTerm N Φ σ n p`**：把 `DN N(s+z)` 展开后的第 n 项
  `(if (n,N)=1 then Λ(n)² else 0)·(Φ̃(s)Φ̃(z)·N^{s+z}·n^{-(1+s+z)})`；
- **`diagIntegrand_eq_tsum`**：点态恒等式 `diagIntegrand N Φ σ p = Σ'_n diagTerm N Φ σ n p`
  （由 `DN_eq_tsum_nat` + `tsum_mul_left`，无需可和性假设）；
- `diagTerm_zero`（n=0 项为 0，Λ(0)=0）、**`continuous_diagTerm`**（每项连续：Mellin 竖线连续 +
  `Continuous.const_cpow` 对 N>0、n>0 的底）。

下一轮（(7.5) 第 5 轮）：证明 `Σ_n ∫⁻‖diagTerm n‖ < ∞`（用 (7.1) 衰减 + `summable_DNmajorant`），
对 `diagIntegrand` 用 `integral_tsum` 交换求和与积分；每项用 `integral_prod_mul` 与两次
`Phi_eq_contour_of_ContDiff` 反演得 `(2π Φ(n/N))²`；定义 `Ddiag N Φ` 并终装 `doubleContourDN = Ddiag`；
再用 `H0Weight` 桥证明与论文 `D(N)=N^{-1}Σ Λ²φ(n/N)²` 一致。

## Round 110（目标 (7.5) 第 5 轮：系数分离与逐项点态界）

`H0Seven12Diag.lean` 本轮：

- `diagCoeff N n := (if (n,N)=1 then Λ(n)² else 0)`（实数系数）及其非负性；
- `diagTerm_eq_coeff`：把第 n 项写成 `(diagCoeff : ℂ) * (Φ̃(s)Φ̃(z)N^{s+z}n^{-(1+s+z)})`；
- **`norm_diagTerm_le`**：逐项点态界
  `‖diagTerm n p‖ ≤ diagCoeff n · n^{-(1+2σ)} · C²N^{2σ} · (1+|p.1|)^{-6}(1+|p.2|)^{-6}`
  （用 (7.1) 衰减、`‖N^{s+z}‖=N^{2σ}`、`‖n^{-(1+w)}‖=n^{-(1+2σ)}`；n=0 项为 0）。

下一轮（(7.5) 第 5 轮续）：`∫⁻` 可和性 `Σ_n ∫⁻‖diagTerm n‖ < ∞`（`lintegral_prod_mul` +
`ENNReal.ofReal_tsum_of_nonneg` + `summable_DNmajorant`），`integral_tsum` 交换求和与积分；
然后每项用 `integral_prod_mul` + 两次 `Phi_eq_contour_of_ContDiff` 反演得 `(2πΦ(n/N))²`，
定义 `Ddiag N Φ` 终装并接 `H0Weight` 桥。

## Round 111（目标 (7.5) 第 5 轮续：∫⁻ 可和性与 integral_tsum）

`H0Seven12Diag.lean` 新增：

- `lintegral_inv_pow_six_lt_top`：`∫⁻_t (1+|t|)^{-6} < ∞`；
- **`lintegral_norm_diagTerm_le`**：`∫⁻_p ‖diagTerm n p‖ ≤ ofReal(coeff·n^{-(1+2σ)}·C²N^{2σ})·(I·I)`
  （`lintegral_prod_mul` + `lintegral_const_mul`）；
- **`tsum_lintegral_norm_diagTerm_ne_top`**：`Σ_n ∫⁻_p ‖diagTerm n p‖ < ∞`
  （`ENNReal.tsum_le_tsum` + `ENNReal.ofReal_tsum_of_nonneg` + `summable_DNmajorant`）；
- **`integral_diagIntegrand_eq_tsum`**：`∫_{ℝ²} diagIntegrand = Σ_n ∫ diagTerm n`
  （`integral_tsum`；`enorm` 形式经 `ofReal_norm'` 对齐）。

下一轮（(7.5) 第 6 轮，收尾）：每项 `integral_prod_mul` + 两次 `Phi_eq_contour_of_ContDiff` 反演得
`(2π Φ(n/N))²`；定义 `Ddiag N Φ`，终装 `doubleContourDN N Φ σ = Ddiag N Φ`（显式假设
`N>0`、`ContDiff ℝ 7 Φ`、边距 `r∈(0,1/6)`、`0<σ≤1/9`）；再证 `Ddiag N Φ = N^{-1}Σ Λ²(H0Weight Φ)²`
与论文形式对接；更新 REMAINING/交接文档标注 Lemma 7.2 完整闭环。


> 修正（Round 111b）：`integral_diagIntegrand_eq_tsum`（`integral_tsum` 交换）本轮**尚未并入**：
> Lean 中 `integral_tsum` 需要 `∫⁻ ‖f‖ₑ`（enorm）形式，与实数 `ENNReal.ofReal ‖f‖` 的转换在本地
> 未能通过类型检查（`ofReal_norm'` 的 typeclass 实例化问题），该引理已暂时移除、留待下一轮处理。
> 其余（`∫⁻` 逐项界、`tsum` 可和性）已编译通过。


## Round 112（(7.5) 第 5 轮收尾：`integral_tsum` 交换并入仓库）

- **`integral_diagIntegrand_eq_tsum` 已并入**：`∫_{ℝ²} diagIntegrand = Σ_n ∫ diagTerm n`，
  enorm 对齐用 `ofReal_norm` + `lintegral_congr` 解决（此前失败点）；
- 最终组装（per-term 反演 `integral_diagTerm`、`Ddiag`、终装 `seven5_double_contour_eq`）本轮草稿
  未通过类型检查（`cpow` 比值恒等式、`integral_prod_mul` 的方向/形式、`field_simp` 残留目标等 5 处），
  按纪律**未提交草稿**，下一步继续：先证 `cpow_ratio_eq n N hN hn w : N^w·n^{-w} = (n/N)^{-w}`，
  再逐项反演与终装。

## Round 113（(7.5) 第 6 轮：终装探针进展与剩余问题清单）

本轮用 `/tmp/probe_final.lean`（import `H0Seven12Diag`，编译约 2 分钟）迭代终装草稿：

**已单独验证通过（可直接粘贴进模块）**：
- `cpow_ratio_eq n N hN hn w : (N:ℂ)^w · (n:ℂ)^{-w} = ((n/N:ℝ):ℂ)^{-w}`
  （`Complex.cpow_add`/`cpow_neg`/`div_cpow_ofReal_nonneg`/`inv_cpow`；`arg=0` 用
  `arg_ofReal_of_nonneg` + `linarith [Real.pi_pos]`）；
- `integral_diagTerm` 的 n=0 分支（`diagTerm_zero` + `diagCoeff N 0 = 0`）；
- 逐项反演主计算框架（`g t = (n/N)^{-(σ+tI)}·Φ̃(σ+tI)`，`∫g = 2πΦ(n/N)`，
  `∫_p diagTerm n = a_n n^{-1}(2πΦ(n/N))²`）的逻辑已理顺。

**剩余 3 个形式化阻塞点**（下一轮重点）：
1. `Phi_eq_contour_of_ContDiff` 的积分里指数写作 `σ + Complex.I * ↑t`，而 `diagTerm` 用
   `σ + ↑t * Complex.I`；`unfold g` 后需先 `dsimp only` 再 `rw [mul_comm Complex.I ↑t]`；
2. `∫_p (g p.1 * g p.2)` 的默认测度与 `integral_prod_mul` 要求的 `volume.prod volume` 不统一：
   试 `have h := integral_prod_mul (μ := volume) (ν := volume) g g; simpa using h` 仍不匹配，
   需查 `volume_prod` 的精确形式或改用显式 `Measure.prod`；
3. 终装中 `(1/2π)²·(2π)²=1`：`ring_nf` 不够，需先 `have hpi : (Real.pi:ℂ) ≠ 0` 再
   `field_simp`（`Real.pi_ne_zero`）。

**当前仓库状态**：`H0Seven12Diag.lean` 已提交部分（Round 108–112）全绿；终装草稿未提交。
下一轮按上述 1→2→3 顺序修完，即可拼出 `seven5_double_contour_eq` 并做文档收尾。

## Round 114（(7.5) 终装完成：Lemma 7.2 (7.5)+(7.6) 完整闭环）

`H0Seven12Diag.lean` 收尾，新增：

- **`cpow_ratio_eq`**：`(N:ℂ)^w · (n:ℂ)^{-w} = ((n/N:ℝ):ℂ)^{-w}`（n,N>0）；
- **`integral_diagTerm`**：`∫_p diagTerm N Φ σ n p = a_n·n^{-1}·(2πΦ(n/N))²`
  （`integral_prod_mul` + 两次 `Phi_eq_contour_of_ContDiff` 反演 + `cpow_ratio_eq`）；
- **`Ddiag N Φ := Σ_n a_n·n^{-1}·Φ(n/N)²`**；
- **终装 `seven5_double_contour_eq`**：
  `doubleContourDN N Φ σ = Ddiag N Φ`，显式假设：`N>0`、`ContDiff ℝ 7 Φ`、
  边距支撑 `supp ⊆ (1/3+r, 2/3−r)`（`0<r<1/6`）、`0<σ≤1/9`。
  其中 `Ddiag N Φ = Σ_(n,N)=1 Λ(n)²/n·Φ(n/N)² = N^{-1}Σ Λ(n)²φ(n/N)² = D(N)`
  （用 φ(n/N)²=(N/n)Φ(n/N)²）。

**结论：Lemma 7.2 的 (7.5) 与 (7.6) 均已完成并入库**。

验证：`lake env lean src/H0Seven12Diag.lean` 绿（0 error / 0 warning），随后 `lake build` +
`audit_all.py` 门禁（见本轮提交）。


## Round 115（不依赖 Lemma 3.4 的三项收尾：L'/L 展开、δ_N 证书、带限消失）

新增四个模块，全部并入 `lakefile.toml`，全量 `lake build`（10014 jobs）+ `audit_all.py`
（656 报告 / 654 声明，越权公理 0）通过。

### `LogDerivEuler.lean`（92 行）
证 `LogDerivEulerExpansion`：`Re s > 1` 时 `logDeriv (LFunction χ) s = -Σ Λ(n)χ(n)n^{-s}`。
用 Mathlib 的 `DirichletCharacter.LSeries_eq_exp_LSeries` 与
`LSeries_twist_vonMangoldt_eq`，只做 `LFunction → LSeries` 与乘法换序的桥接。
另给 `gchi_eq_neg_tsum`（`1/2+w` 形式）与 `summable_vonMangoldt_mul_chi`。

### `DeltaN.lean`（372 行）
- 定义 `deltaN N = √(𝔖(N)/N)·(log N)^{3/2}`；
- 证 `deltaN 90014 < 0.16`、`deltaN 90026 < 0.16`、`deltaN 40022 < 0.19879`；
- 新增 `certified_*_deltaN`：Theorem 7.1 的三个实例从"两个数值假设"减为"一个"。
- 数值输入**全部在 Lean 内证**：
  * `log 90014/90026 < 11.41`、`log 40022 < 10.6`：`exp_one_gt_d9` + 四项 Taylor；
  * `C₂ ≤ 0.6628`：`C₂ = exp(Σ_p log(1-(p-1)⁻²))`，对数项非正，取 `p ≤ 47` 的有限乘积
    （0.662782…）。
- 说明：三个上界比论文印刷区间粗（90014 用 0.16 而非 0.147566…），以避开 log 的
  1e−9 级计算；仍与 ‖T_N‖ 下界不相交。

### `BandVanishing.lean`（143 行）
`lineFourier`、`FourierSupported`、`HlineUnweighted`、`Hweighted`；
证无权重 `H(n)=0`（`e^Ξ<n`），带权版以加权函数的 Fourier 支撑为假设。
**未做**：从"h 带限"推出"加权函数带限"（`1/(1+s)=∫₀^∞ e^{-u(1+s)}du` + Fubini）。

### `EulerFactor43.lean`（59 行）
(4.5) 的局部代数：`(1-(p-1)⁻²)(1+1/(p(p-2)))=1`、
`(p-1)/(p-2)=p/(p-1)·(1+1/(p(p-2)))`、有限集乘积形式。

### 仍未做（诚实边界）
- (4.5) 的无穷乘积装配：`tprod` 按 `p ∣ N` 拆分、与 `C₂` 相消；Mathlib 无现成拆分接口。
- (4.7) 上界 `O(log log N)`：需 Mertens 乘积定理，Mathlib 没有（`grep Mertens Mathlib`
  只命中无关文件）。这不是"小项"。
- (4.7) 下界 `C₂ N/φ(N) ≤ 𝔖(N)`：可做，未做。

## Round 116（(4.5) 无穷乘积装配：除最后一步外全部完成，卡点定位）

新增 `Lemma43Residue.lean`（约 330 行），全量 `lake build`（10015 jobs）+ 审计
（667 报告 / 665 声明，越权公理 0）通过。

### 已证
- `oddPrimeDivisors N`：奇素因子作为 `Finset OddPrime`，成员等价于 `p ∣ N`；
- `singularSeries_eq_prod_oddPrimeDivisors`：`S(N) = 2C₂ ∏_{D}(p-1)/(p-2)`；
- `a_mul_b`、`b_eq_inv_a`、`ratio_mul_a`：三条局部恒等式；
- `totient_ratio`、`totient_ratio_even`：`N/φ(N) = ∏_{p|N} p/(p-1) = 2∏_D p/(p-1)`（偶数 N）；
- `summable_PN_bFactor_term`、`multipliable_PN_bFactor`：PN 项在 `PNindex` 上可和/可乘；
- `PNprod_one_eq_coe`：`PNprod N 1 = ↑(∏'_{PNindex} b_p)`；
- `PNprod_one_eq_compl`：搬到 `OddPrime` 补集 `∏'_{p∤N} b_p`。

### 卡点（本轮最重要的发现）
最后一步是把 `C₂ = ∏_{OddPrime} a_p` 拆成 `D` 与补集之积。`Multipliable.prod_mul_tprod_subtype_compl`
要求 `CommGroup`，而 **ℝ 在乘法下不是群**（0 无逆），`whnf` 在 `CommGroup ℝ` 的实例搜索里
deterministic timeout（最小复现已确认：单独一行 `multipliable_twinProduct.subtype _` 即超时）。

### 下一步（明确）
不要在 ℝ 上做乘积拆分。走**加法群 ℝ**：
`hlog.sum_add_tsum_compl (s := D)` 拆 `∑ log a_p`，再用 `b_p = a_p⁻¹` 得
`∑_{p∤N} log b_p = ∑_{p|N} log a_p - log C₂`，最后 `Real.rexp_tsum_eq_tprod` 取指数
得到 `P_N(1) = A/C₂`。这条路避开了 `CommGroup`，`DeltaN` 里已经用过同样的 `sum_add_tsum_compl`。

## Round 117（(4.5) 完整闭合：主恒等式 + 留数形式）

`Lemma43Residue.lean` 收尾。全量 `lake build`（10015 jobs）+ 审计
（677 报告 / 675 声明，越权公理 0）通过。

### 新增
- `totient_ratio` / `totient_ratio_even`：`N/φ(N)=∏_{p|N}p/(p-1)=2∏_{p odd|N}p/(p-1)`（偶数 N）；
- `bFactor_pos`、`a_pos`、`log_bFactor_eq`、`log_summable_odd`；
- `real_key_gen`：对抽象 `D` 的实数恒等式
  `(2C₂∏_D (p-1)/(p-2)) · ∏'_{p∉D} b_p = N/φ(N)`；
- `real_key`：`D = oddPrimeDivisors N` 的实例；
- **`singularSeries_mul_PNprod_one`**：`S(N)·P_N(1) = N/φ(N)`（偶数 N，复数形式）；
- **`SN_residue`**：`Tendsto (fun w => (w-1)·S_N(w)) (𝓝[≠]1 ⊓ 𝓟{Re w>1}) (𝓝 (N/φ))`
  —— 字面意义的留数。

### 关键实现教训（可复用）
1. **ℝ 乘法不是群**：`Multipliable.prod_mul_tprod_subtype_compl` 需要 `CommGroup`，
   直接对 ℝ 用会在 `CommGroup ℝ` 实例搜索里 `whnf` 死循环（最小复现：一行 `subtype` 即超时）。
   正确路线：在加法群 ℝ 上拆 `tsum`（`sum_add_tsum_compl`），再 `Real.rexp_tsum_eq_tprod` 取指数。
2. **隐式 `f` 推断超时**：`Real.rexp_tsum_eq_tprod` 在子类型 coercion 上推断 `f` 会超时，
   必须写 `@Real.rexp_tsum_eq_tprod ι f hpos hsum`。
3. **补集类型**：`sum_add_tsum_compl` 给出 `↥(Dᶜ)`，与 `{p // p ∉ D}` 只是定义等价；
   全部统一成 `↥(Dᶜ)`，否则 `rw` 找不到模式。
4. **泛型 `D`**：把证明写成对任意 `D : Finset OddPrime` 的 `real_key_gen`，
   最后用 `rfl` 代回 `oddPrimeDivisors N`，避免在每一步展开 `Finset.map/attach`。

## Round 118（(4.7) 上下界 + 带权 H(n)=0：非 Lemma 3.4 项收尾）

新增两个模块，全量 `lake build`（10017 jobs）+ 审计（701 报告 / 699 声明，越权公理 0）通过。

### `Lemma43Bounds.lean`（约 330 行）：(4.7) 的两侧，且**不需要 Mertens**

论文的上界 `S(N) ≪ (N/φ) log log N` 走 Mertens 乘积定理，Mathlib 没有；但这条路线既不必要也不锐。

- 记 `a_p = 1 - (p-1)⁻²`、`b_p = 1 + 1/(p(p-2)) = a_p⁻¹`，由 `(p-1)/(p-2) = p/(p-1)·b_p` 得
  `S(N) = 2C₂ (∏_D p/(p-1)) / ∏_D a_p`（`D` = `N` 的奇素因子）；
- `C₂ = (∏_D a_p)·(∏_{p∉D} a_p)`，补集因子都 `≤1` ⇒ `∏_D a_p ≥ C₂`（走加法群：
  `sum_add_tsum_compl` + `tsum_nonpos` + `Real.exp_le_exp`）；
- 于是 `S(N) ≤ 2 ∏_D p/(p-1) ≤ 2N/φ(N)`；偶数 `N` 时 `N/φ = 2∏_D p/(p-1)`，得 `S(N) ≤ N/φ(N)`；
- 下界 `C₂ N/φ(N) ≤ S(N)` 由 `(p-1)/(p-2) ≥ p/(p-1)` 与 `N/φ ≤ 2∏_D p/(p-1)` 得到。

结论：`S(N) ≍ N/φ(N)`。论文的 `log log N` 是证明路线的产物，不是真实量级。论文原文形式作为推论保留
（`singularSeries_le_loglog`，条件 `2 ≤ log log N`）。

**实现坑**：这个 Mathlib 快照**没有** `IsOrderedMonoid ℝ` / `MulLeftMono ℝ`，`Finset.prod_le_prod`、
`prod_le_prod_of_subset_of_one_le`、`tprod_le_one` 对实值乘积都不可用（`whnf` 直接报实例缺失）。
乘积比较改为手写归纳 `prod_le_prod_real_odd`（注意 `MellinDecaySix` 已有 ℕ 版的 `prod_le_prod_real`，
重名会让 `audit_all.lean` 的 `import` 失败）。

### `BandVanishingWeighted.lean`（约 230 行）：带权 `H(n)=0`

旧版 `BandVanishing.Hweighted_eq_zero` 以"加权函数 `t ↦ g(t)/(1+σ+it)` 带限"为假设——这对带限 `g`
其实是**假的**（乘 `1/(1+σ+it)` 会抹开频率）。本模块把论文的论证真正做出来：

- `laplace_integral`：`∫_0^∞ e^{-ru} du = 1/r`（`Re r > 0`）。用
  `integral_Ioi_of_hasDerivAt_of_tendsto'`，原函数 `-r⁻¹e^{-ru}`，极限用 `‖e^{-ru}‖ = e^{-Re(r)u} → 0`；
- `inv_one_add_eq_laplace`：`1/(1+σ+it) = ∫_0^∞ e^{-u(1+σ+it)}du`；
- `Hweighted_eq_zero_of_integrable`：`g ∈ L¹`、`FourierSupported Ξ g`、`σ > -1`、`n > e^Ξ` ⇒ `H(n)=0`。
  Fubini 用 `integral_integral_swap`（`(volume.restrict (Ioi 0)).prod volume`），主导函数
  `e^{-(1+σ)u}‖g(t)‖` 由 `Integrable.mul_prod` 给出；内层积分在 `ξ+u > Ξ` 处为 0
  （`u>0` 只把频率往**正**方向推，这正是权重不破坏消失的原因）。

**仍未做（诚实边界）**：没有从"`h` 是 Schwartz 带限函数"自动导出 `g = \overline{h(σ+·)} ∈ L¹` 与
`FourierSupported Ξ g`（需要 `h` 的衰减与支撑假设）；论文的 `Γ_N` 是两条竖线，本模块只处理单条。

## Round 119（Γ_N 双线与带限前提的导出）

新增 `BandLimitedContour.lean`（约 150 行），全量 `lake build`（10018 jobs）+ 审计
（707 报告 / 705 声明，越权公理 0）通过。

### 桥接
`lineFourier_eq_fourier`：`lineFourier f ξ = 𝓕 f (ξ/(2π))`。`lineFourier` 用 `e^{-iξt}`，
Mathlib 的 `𝓕` 用 `e^{-2πiξt}`；因子集中在 `bandRadius Ξ = Ξ/(2π)`。

### 导出 L¹ 与 FourierSupported
取 Schwartz 密度 `Ψ`，`tsupport Ψ ⊆ [-bandRadius Ξ, bandRadius Ξ]`，令 `g = 𝓕⁻ Ψ`：
- `integrable_fourierInv`：Schwartz ⇒ 可积；
- `fourierSupported_fourierInv`：`lineFourier g ξ = Ψ(ξ/(2π))`（反演），`Ξ < |ξ|` ⇒
  `ξ/(2π) ∉ [-Ξ/2π, Ξ/2π]` ⇒ `Ψ(ξ/2π) = 0`。

### 论文的 Γ_N（两条竖线）
`HcontourWeighted α β gα gβ n = Hweighted α gα n + Hweighted β gβ n`；
`HcontourWeighted_eq_zero`（两线同一带宽 ⇒ 和为零）；
`HcontourWeighted_eq_zero_of_schwartz`（端到端：两个 Schwartz 带限密度 + `n > e^Ξ`）。

### 说明
`bandRadius` 上的 `2π` 不是笔误：它只是把 Mathlib 的傅立叶约定换成 `lineFourier` 的约定，
使最终阈值仍是论文的 `n > e^Ξ`。反演用 Schwartz 空间的 `𝓕 (𝓕⁻ Ψ) = Ψ`（`simp` 可解）。
## Round 120（目标 Lemma 3.4 第 1 轮：可行性研究与双轨方案）

本轮为只读研究与文档落盘（无 Lean 代码改动）：

- 核对论文 §3.3：**Lemma 3.4 依赖 Lemma 3.3 的 (3.4) L'/L 零点展开与 (3.5) 单位条带零点计数**；
  Lemma 3.3 在论文中明确写 “For the following results, see [7]”——是外引标准结果，论文自身未证；
- Mathlib/grh-compact/仓库盘点（证据见下文文件）：可用 GRH 定理（`GRHAvailable`）、Dirichlet L 的
  解析延拓与泛函方程（`DirichletContinuation`）、Nevanlinna 值分布（`ValueDistribution`，含
  `logCounting`/`FirstMainTheorem`）；缺：L 函数条带零点计数、Hadamard/Weierstrass 因子分解、
  复 Gamma 的 Stirling 界；
- 路线判定：Track 1（主路线）把 (3.4)/(3.5)/复 Stirling 参数化为显式假设，形式化 (3.6)/(3.8)/(3.9)
  并接入 Thm 3.1/3.2，剩余假设逐条记录；Track 2 研究探针用 Nevanlinna + 泛函方程尝试消去；
- 文档：新增 `docs/LEMMA34-FEASIBILITY.md`；`docs/REMAINING.md` §二 与 `lean/HANDOFF.md` §10 同步。

下一轮（R2）：建立 `Lemma34Hyp.lean` 假设 API 与 `Zchi`/`gchi` 定义骨架，入 lakefile roots 并编译。

## Round 121（目标 Lemma 3.4 第 2 轮：`Lemma34Hyp.lean` 骨架入库）

新增 `lean/paper/src/Lemma34Hyp.lean`（约 140 行），并入 `lakefile.toml` roots；
`lake build Lemma34Hyp` 成功（9047 jobs），`lake env lean` 0 error / 0 warning（唯一 warning 是
Mathlib 的 module-system 提示，属于仓库既有跳过类别）。

内容（全部为定义与假设结构，不含任何未证定理）：

- `GammaLogDeriv s = logDeriv Complex.Gamma s`（Γ′/Γ）；
- `primChar χ = χ.primitiveCharacter`，及 `instNeZeroConductor`（conductor 非零实例）；
- `completedPrimitiveL χ u = (d_χ/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*)`（论文 Lemma 3.3 前的 completed 原特征 L）；
- `echi χ u`：(3.7) 的 Euler 因子修正（对 p|N、p∤d_χ 的有限和）；
- `Zchi γ s`：(3.6) 的对角零点求和（由枚举 γ 定义，收敛性留待 R3 证明）；
- `ZeroEnumeration χ`：零点虚部枚举（单调、两端趋于 ±∞、零点对应与完备性、(3.5) 计数界）；
- `Lemma33Data χ Z`：论文引用 [7] 的 (3.4) Mittag-Leffler 零点展开 + 标准 Stirling 的
  `Γ′/Γ(3/4+s/2) − Γ′/Γ(3/2) = O_I(log(|t|+2))` 假设束。这是 Lemma 3.4 唯一的剩余假设来源。

关键公式已用 PDF 渲染图（pdftoppm + 视觉核对）确认：`(3.8)` 中 `(2,χ)` 是 `(L′/L)(2,χ)`，
且 (3.4) 是对 completed 原特征 L 的零点展开（这一符号/结构在 OCR txt 中丢失）。

下一轮（R3）：从 `ZeroEnumeration.count_bound` 推零点计数推论（里程碑 (b) 的 N(T) 形式），
并证 `Zchi` 的局部绝对一致收敛。

## Round 122（目标 Lemma 3.4 第 3 轮：里程碑 (b) 零点计数 `N(T)` 完成）

新增 `lean/paper/src/Lemma34ZeroCount.lean`（约 190 行），并入 lakefile roots；
`lake build Lemma34ZeroCount` 成功（9048 jobs），0 error / 0 warning。

内容：

- `unitStripCount γ t = # {n | t ≤ γ n < t+1}`、`zeroCountUpTo γ T = # {n | |γ n| ≤ T}`；
- **`zeroCountUpTo_le`**：对任意 `ZeroEnumeration χ`，存在 `C' ≥ 0` 使
  `∀ T ≥ 0, #{n : |γ n| ≤ T} ≤ C'·(T+2)·log(d_χ·(T+2))`，即论文 (3.5) ⇒ 全局零点计数
  `N(T) ≪ log N · T log T`。

证明结构：用 `K = ⌊T⌋₊+2`，把 `[-T,T]` 覆盖为 `2K+1` 个单位条带 `[j,j+1)`（`Int.floor` 定 j，
`-K ≤ j ≤ K`）；由 (3.5) 每条带 cardinal ≤ `C·log(d(|j|+2))` 求和；再证 `log(d(K+2)) ≤ 2log(d(T+2))`
与 `2K+1 ≤ 3(T+2)` 得常数 `C' = 6C`。

注：为使 (3.5) 的有限性真实（`Set.ncard` 对无限集为 0），`ZeroEnumeration` 的计数字段已改为
`strip_card_bound`：每个单位条带给出显式有限 `Finset` 与 cardinal 界（`Lemma34Hyp.lean` 同步更新）。

下一轮（R4）：证 `Zchi` 的局部绝对一致收敛（配对项 O(1/(1+γ²)) + 二进分组），并开始 (3.8) 恒等式。

## Round 123（目标 Lemma 3.4 第 4 轮：(3.6) 的零点级数恒等式完成）

新增 `lean/paper/src/Lemma34Zchi.lean`（约 60 行），并入 lakefile roots；
`lake build Lemma34Zchi` 成功（9048 jobs），0 error / 0 warning。

**终装定理 `Zchi_eq_logDeriv`**：对任意 `ZeroEnumeration χ` 与 `Lemma33Data χ Z`，
`0 < s.re` 时

```
logDeriv Λ (1/2+s) − logDeriv Λ 2 = Zchi γ s
```

其中 `Λ = completedPrimitiveL χ`，`Zchi γ s = Σ' n, ((s−iγ_n)⁻¹−(3/2−iγ_n)⁻¹)`。
证明直接把 (3.4)（`Lemma33Data.mittag_leffler`）用 `u=1/2+s, u₀=2` 实例化；
“不在零点上”的两个前提由实部给出（`re(1/2+iγ)=1/2 < 1/2+re s`），无需 GRH 或非零性输入。

这就把 (3.6) 与 (3.8) 接了起来：下一步只需展开 `Λ′/Λ` 中三项（幂权、Γ、L*）的对数导数，
并用 `L′/L = L*′/L* + e_χ` 得到 (3.8) 的最终形式。

下一轮（R5）：`logDeriv_completedPrimitiveL`（乘积/链式法则 + cpow/Γ 的对数导数）与 (3.8) 恒等式。

## Round 124（目标 Lemma 3.4 第 5 轮：(3.8) 恒等式完成）

新增 `lean/paper/src/Lemma34Identity.lean`（约 250 行），并入 lakefile roots；
`lake build Lemma34Identity` 成功（9852 jobs），0 error / 0 warning。

内容：

- `logDeriv_const_cpow_affine`：`logDeriv (u ↦ c^((u+1)/2)) u = ½ log c`（`c≠0`）；
- `logDeriv_gamma_affine`：`logDeriv (u ↦ Γ((u+1)/2)) u = ½ Γ′/Γ((u+1)/2)`（`Re u>1/2`）；
- `logDeriv_completedPrimitiveL_apply`：
  `Λ′/Λ(u) = ½log(d/π) + ½Γ′/Γ((u+1)/2) + (L*′/L*)(u)`；
- `logDeriv_completedPrimitiveL_sub`：两次相减时 `½log(d/π)` 抵消；
- **`gchi_eq_lemma34`（即 (3.8)）**：
  `g_χ(s) = Z_χ(s) + (L′/L)(2,χ) − ½[Γ′/Γ(3/4+s/2) − Γ′/Γ(3/2)] + e_χ(1/2+s) − e_χ(2)`，
  由 `Zchi_eq_logDeriv`（R4）+ `logDeriv_completedPrimitiveL_sub` + Euler 因子关系推出。

剩余显式假设（全部在定理签名中）：
1. `Lemma33Data`：论文引用的 Lemma 3.3 的 (3.4)（零点展开）与 (3.5)（单位条带计数），
   以及标准 Stirling 的 `Γ′/Γ` 条带界；
2. `heuler : (L′/L)(·,χ) = (L*′/L*)(·) + e_χ(·)`（`Re>1/2`）——论文的初等 Euler 乘积关系，
   尚未形式化，作为显式假设逐条记录；
3. `hχodd : χ.Odd`（论文的 χ ∈ X_N^-）、`N>0`、`0<Re s`。

GRH 在此处通过 `GRHAvailable` 的右半平面非零定理进入（用于 `logDeriv` 乘积中 `L*≠0`）。

下一轮（R6）：(3.9) 的 log²N 增长界（`zeroCountUpTo_le` 二进分组 + 条带计数 + `gamma_stirling`）。

## Round 125（目标 Lemma 3.4 第 6 轮：(3.9) 技术方案落盘，尚未完成）

本轮**没有**新增 Lean 定理，产出一份精确的 (3.9) 技术方案
`docs/LEMMA34-39-PLAN.md`（诚实标注：工作未完成）：

- 识别出关键工具：Mathlib `summable_of_sum_le`（非负实函数若所有有限和一致有界则 `Summable`），
  因此 (3.9) 的核心是证明零点级数的一致有限和界，无需先构造可和优级数；
- 给出论文证明的精确三段估计：近区单位条带（用 (3.5)）、远区二进分组（用
  `Lemma34ZeroCount.zeroCountUpTo_le`）、Γ 差项（用 `Lemma33Data.gamma_stirling`）与 e_χ 项
  （有限素因子和，`Σ log p ≤ log N`）；
- 记录了 Lean 落点（逐项界 → 有限和界 → `Summable` → `norm_tsum_le_tsum_norm` → 组装 (3.9)）
  与退路（多项式界，对下游围道平移足够但不得冒充 (3.9)）。

当前 Lemma 3.4 状态：**(3.6) ✅、(3.8) ✅、(3.9) 分析中**；剩余假设见 `Lemma34Identity` 的
签名与本文档。下一轮（R7）实现逐项界与有限和界。

## Round 126（目标 Lemma 3.4 第 7 轮：(3.9) 终装定理（显式残余估计））

新增 `lean/paper/src/Lemma34Growth.lean`（约 180 行），并入 lakefile roots；
`lake build Lemma34Growth` 成功（9853 jobs），0 error / 0 warning。

内容：

- `Lemma34Residual χ Z`（`Prop` 结构）：把 Lemma 3.4 中**尚未形式化**的三个估计逐条写成显式假设：
  1. `zero_sum_growth`：`‖Z_χ(σ+it)‖ ≤ C_I log(N(T+2))(1+log(T+2))`（来自 (3.5) 的零点级数界）；
  2. `echi_growth`：`‖e_χ(1/2+s)‖ ≤ C_I log(N(T+2))`、`‖e_χ(2)‖ ≤ C_I log(N+2)`；
  3. `log_deriv_two_growth`：`‖(L′/L)(2,χ)‖ ≤ C log(N+2)`；
- **`gchi_growth_of_residual`（(3.9) 的终装形式）**：
  `g_χ(σ+it) ≪_I log(N(T+2))·(1+log(T+2))`，条带 `I=[a,b]`、`χ∈X_N^-`、`N≥2`，
  由 `gchi_eq_lemma34`（R5）+ `Lemma33Data.gamma_stirling` + 上述三个估计用三角不等式组装。

**诚实标注**：这不是无假设的 (3.9)：三个残余估计是论文 Lemma 3.4 证明中由 (3.5) 与初等
Euler 因子界推出的部分，尚未形式化（Track 2，路线见 `docs/LEMMA34-39-PLAN.md`）。R7 的成果是
把 (3.9) 的“组装部分”完全形式化，并精确定位剩余分析：只剩这三个估计。

当前状态：Lemma 3.4 的 (3.6) ✅、(3.8) ✅、(3.9) 显式假设版 ✅；无假设版 (3.9) 待 Track 2。

## Round 127（目标 Lemma 3.4 第 8 轮：消去 `echi_growth` 残余估计）

新增 `lean/paper/src/Lemma34EchiBound.lean`（约 150 行），并入 lakefile roots；
`lake build` 两个模块成功，0 error / 0 warning。

内容：

- `sum_log_primeFactors_le`：`Σ_{p|N} log p ≤ log N`（用 `Nat.prod_primeFactors_dvd` + `log_prod`）；
- `norm_cpow_sub_char_ge`：`‖p^u − χ*(p)‖ ≥ √2 − 1`（用 `DirichletCharacter.norm_le_one`、
  `Complex.norm_cpow_eq_rpow_re_of_pos` 与 `p ≥ 2`、`Re u > 1/2`）；
- **`norm_echi_le`**：`Re u > 1/2` 时 `‖e_χ(u)‖ ≤ log N / (√2 − 1)`。

**集成**：从 `Lemma34Growth.Lemma34Residual` 中删除了 `echi_growth` 字段，
(3.9) 的组装定理改用已证的 `norm_echi_le`；残余估计从 3 个减为 **2 个**：
`zero_sum_growth`（零点级数）与 `log_deriv_two_growth`（`(L′/L)(2,χ)` 的界）。

下一轮（R9）：证 `log_deriv_two_growth`（用 `gchi_eq_neg_tsum` 在 `w=3/2` 处 +
`vonMangoldt_le_log` + P-级数收敛），把残余减到 1 个。

## Round 128（目标 Lemma 3.4 第 9 轮：消去 `log_deriv_two_growth`，残余只剩零点级数）

新增 `lean/paper/src/Lemma34LDerivTwo.lean`（约 160 行），并入 lakefile roots；
`lake build` 两个模块成功，0 error / 0 warning。

内容：

- `vonMangoldt_le_two_sqrt`：`Λ(n) ≤ 2√n`（`Λ ≤ log n = 2log√n ≤ 2(√n−1)`）；
- `vonMangoldt_div_sq_le`：`Λ(n)/n² ≤ 2 n^{-3/2}`；
- `summable_vonMangoldt_div_sq`：`Σ Λ(n)/n²` 收敛（与 `2n^{-3/2}` 比较，
  `Real.summable_nat_rpow`）；
- `logDeriv_two_bound`：`‖(L′/L)(2,χ)‖ ≤ Σ Λ(n)/n²`（用 `gchi_eq_neg_tsum` 在 `w=3/2`、
  `norm_tsum_le_tsum_norm`、`Summable.tsum_le_tsum`，`‖χ(n)‖ ≤ 1`）；
- **`log_deriv_two_growth_holds`**：存在（与 χ 无关的）常数 `B` 使
  `‖(L′/L)(2,χ)‖ ≤ B ≤ B·log(N+2)`；该字段从 `Lemma34Residual` 中删除。

**当前 `Lemma34Residual` 只剩一个字段**：`zero_sum_growth`（零点级数 `Z_χ` 的条带界），
即 (3.9) 的最后一块分析。其余全部已证或已显式假设于 `Lemma33Data`（论文引用的 (3.4)/(3.5) +
标准 Stirling）。

下一轮（R10）：主攻 `zero_sum_growth`——按 `docs/LEMMA34-39-PLAN.md` 实现逐项界 + 有限和界
（`summable_of_sum_le`）+ 二进分组。

## Round 129（目标 Lemma 3.4 第 10 轮：(3.9) 的逐项界完成）

新增 `lean/paper/src/Lemma34ZeroTerm.lean`（约 200 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

**`norm_Zchi_term_le`**：对 `0 < a ≤ b`、`s = σ+it`、`a ≤ σ ≤ b`、`γ ∈ ℝ`，

```
‖1/(s−iγ) − 1/(3/2−iγ)‖
  ≤ 4(a+1)(b+2)/a · (|t|+2) / ((1+|t−γ|)(1+|γ|))
```

证明：配对恒等式 + `‖3/2−s‖ ≤ (b+2)(|t|+2)`、`‖s−iγ‖ ≥ max(σ,|t−γ|)`、
`‖3/2−iγ‖ ≥ max(3/2,|γ|)`、`Complex.norm_le_abs_re_add_abs_im`。

这是 (3.9) 逐项估计的基础：下一轮把它对有限 `Finset` 求和、再对单位条带/二进分组求和，
用 `summable_of_sum_le` 得 `Summable` 与 `‖Z_χ‖` 的界。

## Round 130（目标 Lemma 3.4 第 11 轮：条带求和的代数骨架）

新增 `lean/paper/src/Lemma34StripSum.lean`（约 110 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

内容（(3.9) 近区求和的代数基础）：

- `sum_range_inv_mul`：部分分式恒等式
  `Σ_{j=0}^{n} 1/((1+j)(1+n−j)) = 2·(Σ_{j=0}^{n} 1/(1+j))/(n+2)`；
  （用 `1/(ab) = (1/a+1/b)/(a+b)` 与 `Finset.sum_range_reflect` 重指标）
- `sum_range_inv_succ_le`：`Σ_{j=0}^{n} 1/(1+j) ≤ 1 + log(n+1)`（归纳 +
  `log((n+1)/(n+2)) ≤ −1/(n+2)`）。

这两个引理把“近区单位条带求和”化到 `log/T` 量级：对实数 `t`、整数 `j∈[0,⌊t⌋]`，
`Σ 1/((1+j)(1+t−j)) ≤ Σ 1/((1+j)(1+⌊t⌋−j)) ≤ 2(1+log(t+2))/(t+1)`。

下一轮（R12）：把该估计用于真实条带区间（正/负 j、j>t 的分段）与远区二进分组，
组装一致有限和界。

## Round 131（目标 Lemma 3.4 第 12 轮：阶段验收文档）

新增 `docs/LEMMA34-STATUS.md`：逐条列出已完成的 9 个模块与终装定理、剩余假设
（`Lemma33Data`、`heuler`、`zero_sum_growth`、以及 Thm 3.1/3.2 围道平移的未形式化部分），
并给出剩余 Lean 工作的精确步骤。

本轮无 Lean 代码改动；目的是把目标验收口径固定下来，避免后续轮次重复/遗漏。

下一轮（R13）：继续 `zero_sum_growth`——把 `norm_Zchi_term_le` 的有限和界按单位条带
与二进分组实现，先用 `summable_of_sum_le` 打通可和性与 `tsum` 界。

## Round 132（目标 Lemma 3.4 第 13 轮：局部区间零点计数）

新增 `lean/paper/src/Lemma34LocalCount.lean`（约 150 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

**`zeroCount_interval_le`**：由 (3.5) 的逐单位条带计数推出任意区间的计数——

```
#{n ∈ S : A ≤ γ_n ≤ B} ≤ 2C·(B−A+2)·log(d_χ·(max|A|,|B|+2))
```

证明：把区间按 `⌊A⌋ … ⌊B⌋` 的单位条带覆盖，`Finset.card_biUnion_le` 归约到各条带；
每条带计数用 `strip_card_bound`；再对 `k ∈ [⌊A⌋,⌊B⌋]` 统一放缩
`log(d·(|k|+2)) ≤ 2log(d·(M+2))`，条带数 ≤ `B−A+2`。

这是 (3.9) 里二进分组（按 `|t−γ|`/`|γ|` 分组）所需的局部计数工具：
壳层 `|γ|∈[2^k,2^{k+1})` 或 `|t−γ|∈[2^k,2^{k+1})` 的零点数现在都有显式上界。

下一轮（R14）：用该引理做壳层求和，证明有限 `Finset` 上
`Σ T/((1+|t−γ|)(1+|γ|)) ≪ log(NT)(1+logT)`。

## Round 133（目标 Lemma 3.4 第 14 轮：二进壳层逐点引理）

新增 `lean/paper/src/Lemma34Shell.lean`（约 70 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

内容（(3.9) 二进分组求和的逐点部分）：

- `exists_pow_two_gt`：任意实数的某个 `2^k` 上界（`pow_unbounded_of_one_lt`）；
- `dyadicIndex x = Nat.find (exists_pow_two_gt x)`：最小壳层指标；
- `dyadicIndex_spec`：`x < 2^{dyadicIndex x}`；
- `dyadicIndex_min`：`k < dyadicIndex x → 2^k ≤ x`；
- **`inv_one_add_le_dyadic`**：`x ≥ 0 ⇒ 1/(1+x) ≤ 2·(1/2)^{dyadicIndex x}`。

这两个性质正是壳层求和需要的：同壳层的 `d = |t−γ|` 满足 `d < 2^k`（可用局部计数
引理控制个数），且每项被 `2·2^{-k}` 控制。下一轮把壳层指标拉回 `Finset` 求和，
得到 `Σ_{n∈S} 1/(1+d_n) ≪ log(NT)·log T`。

## Round 134（目标 Lemma 3.4 第 15 轮：壳层求和引理）

新增 `lean/paper/src/Lemma34ShellSum.lean`（约 90 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

**`sum_inv_one_add_le_shell`**：对有限 `S`、`d : ι → ℝ`、`0 ≤ d i < 2^K`，

```
Σ_{i∈S} 1/(1+d i) ≤ Σ_{j<K+1} 2·(1/2)^j · #{i∈S : d i < 2^j}
```

证明：用 `dyadicIndex` 把每个指标分到壳层（`Nat.find` 最小性保证 `d<2^k` 且
`1/(1+d) ≤ 2·2^{-k}`），`Finset.sum_fiberwise_of_maps_to` 做纤维分解，
`Finset.card_le_card` 把 `{k_i=j}` 嵌入 `{d_i<2^j}` 后逐壳层放缩。

这是 (3.9) 近区求和的最后一块：下一轮把 `#{d<2^j}` 用 `zeroCount_interval_le`
（区间 `[t−2^j, t+2^j]`）替换，得到 `Σ 1/(1+|t−γ|) ≪ log(NT)·log T`。

## Round 135（目标 Lemma 3.4 第 16–17 轮：近区零点加权和估计）

新增 `lean/paper/src/Lemma34NearSum.lean`（约 170 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

**`sum_inv_one_add_abs_sub_le`**：对有限零点集 `S`、`|t−γ_n| < 2^K`，

```
Σ_{n∈S} 1/(1+|t−γ_n|) ≤ 32·C·(K+1)·log(d_χ·(|t|+2^K+2))
```

证明：`sum_inv_one_add_le_shell` 壳层分解 → 每个壳层 `{|t−γ|<2^j}` 用
`zeroCount_interval_le`（区间 `[t−2^j, t+2^j]`，宽 `2^{j+1}+2`）计数 → 统一放缩
`log(d(max+2)) ≤ L` → 逐壳层 `≤32·C·L` → 共 `K+1` 层。

这是 (3.9) 近区（`|γ|≥T/2` 时 `term ≤ 2K/(1+d)`；`|γ|<T/2` 时用 `1/(1+|γ|)` 同法）
求和的关键；剩余：远区 `T/γ²`（用初始段计数 `zeroCountUpTo_le` + 几何级数）与最终组装。

## Round 136（目标 Lemma 3.4 第 18 轮：远区几何级数工具）

新增 `lean/paper/src/Lemma34Geom.lean`（约 110 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

内容（(3.9) 远区 `T/γ²` 求和所需的初等估计）：

- `geom_range_le_two`：`Σ_{m<N} (1/2)^m ≤ 2`（加强归纳 `≤ 2−2·2^{-N}`）；
- `sum_pow_halves_le_two`：任意有限 `M ⊆ ℕ`，`Σ_{m∈M} (1/2)^m ≤ 2`（`M ⊆ range(sup+1)`）；
- `sum_pow_halves_shift_le`：`Σ_{m∈M} (1/2)^{J0+m} ≤ 2·(1/2)^{J0}`；
- `succ_add_cast_le_mul_pow_two`：`J0+1+m ≤ (J0+1)·2^m`；
- `succ_cast_mul_pow_halves_le`：`(J0+1+m)·(1/2)^{J0+m} ≤ (J0+1)·(1/2)^{J0}`。

这些引理用于远区壳层求和：贡献 `≲ (log d + j)·2^{-j}`，用 `(j+1) ≲ (J0+1)2^{j−J0}`
把尾和化为纯几何级数，得到 `Σ_{|γ|≥2T} T/γ² ≪ log(d(T+2))`。

下一轮（R19）：实现远区壳层求和（初始段计数 `zeroCountUpTo_le` + 本轮的几何估计），
然后组装 `zero_sum_growth`。

## Round 137（目标 Lemma 3.4 第 19 轮：加权几何尾和）

新增 `lean/paper/src/Lemma34GeomWeighted.lean`（约 160 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

内容（远区壳层 `(j+1)2^{-j}` 型尾和）：

- `geom_range_mul_le_four`：`Σ_{m<N} m·(1/2)^m ≤ 4`（加强归纳）；
- `sum_mul_pow_halves_le_four`：任意有限 `M⊆ℕ` 同界 4；
- `sum_shift_eq`：`Σ_{j∈J} g(j−J0) = Σ_{m∈image} g m`（`Finset.sum_image`）；
- `sum_pow_halves_tail_le`：`J⊆[J0,∞)` 时 `Σ_{j∈J}(1/2)^j ≤ 2·(1/2)^{J0}`；
- **`sum_succ_mul_pow_halves_tail_le`**：
  `Σ_{j∈J}((j:ℝ)+1)·(1/2)^j ≤ 2·((J0:ℝ)+3)·(1/2)^{J0}`。

证明：令 `m=j−J0`，`(j+1)2^{-j} = (J0+1)2^{-J0}2^{-m} + 2^{-J0}·m2^{-m}`，
再用 `sum_pow_halves_le_two` 与 4 界。

这两条尾和引理正是远区壳层求和所需：每层贡献 `≲ (log d + j+1)2^{-j}`，
对 `j≥J0` 求和后 `≲ (J0+3)2^{-J0}(log d + J0)`，乘 `T·2^{-J0}≤1/2` 即 `≪ log(N(T+2))`。

下一轮（R20）：实现远区 `T/γ²` 壳层求和并组装 `zero_sum_growth`。

## Round 138（目标 Lemma 3.4 第 20 轮：远区零点加权和 `Σ T/γ²`）

新增 `lean/paper/src/Lemma34FarSum.lean`（约 400 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

**`sum_far_le`**：对有限零点集 `S`，

```
Σ_{n∈S, |γ_n|≥2T} T/γ_n² ≤ C·(1+log(|t|+4))·(1+log(d_χ·(|t|+4))),  T=|t|+2
```

证明结构：
1. 令 `R=2T`、`J0=dyadicIndex R`、`kfun n = dyadicIndex |γ_n|`，远区零点的壳层 `kfun n ≥ J0`；
2. 逐点界 `T/γ² ≤ 4T·4^{-kfun n}`（由 `2^{k-1} ≤ |γ|` 得 `γ² ≥ 4^{k}/4`）；
3. `Finset.sum_fiberwise_of_maps_to` 按壳层分解；
4. 每壳层计数用 `zeroCount_interval_le`（区间 `[−2^j, 2^j]`），对数统一放大；
5. 每壳层 `≲ T·4^{-j}·2^{j}·(1+log d)(j+3) = T(1+log d)(j+3)2^{-j}`；
6. 尾和用 `Lemma34GeomWeighted` 的两条几何引理求和；
7. `T·2^{-J0} ≤ 1/2`（因 `2·T < 2^{J0}`），`J0+3` 用 `2^{J0−1} ≤ 2T` 取对数控制为 `O(1+log T)`。

至此 `zero_sum_growth` 所需的三个区域估计已全部就位：
- 近区 `|γ|<T/2`：可复用 `sum_inv_one_add_abs_sub_le`（t=0）；
- 中区 `T/2≤|γ|<2T`：复用 `sum_inv_one_add_abs_sub_le`（K=dyadicIndex(3T)）；
- 远区 `|γ|≥2T`：本轮 `sum_far_le`。

下一轮（R21）：三区汇总 → 有限和一致界 → `summable_of_sum_le` + `Real.tsum_le_of_sum_le`，
消去 `Lemma34Residual.zero_sum_growth`，使 (3.9) 无残余假设。

## Round 139（目标 Lemma 3.4 第 21 轮：三区点态因子与 dyadic 对数界）

新增 `lean/paper/src/Lemma34Region.lean`（约 160 行），并入 lakefile roots；
`lake build` 成功，0 error / 0 warning。

内容（`zero_sum_growth` 三区估计的初等因子，独立成引理便于组装）：

- `small_factor`：`|γ| < (|t|+2)/2 ⇒ |t|+2 ≤ 4(1+|t−γ|)`；
- `mid_factor`：`(|t|+2)/2 ≤ |γ| ⇒ |t|+2 ≤ 2(1+|γ|)`；
- `far_factor`：`γ≠0`、`2(|t|+2) ≤ |γ| ⇒
  (|t|+2)/((1+|t−γ|)(1+|γ|)) ≤ 2(|t|+2)/γ²`；
- `pow_dyadicIndex_le`：`x≥1 ⇒ 2^{dyadicIndex x} ≤ 2x`；
- `dyadicIndex_le_log`：`x≥1 ⇒ dyadicIndex x + 1 ≤ 16(1+log(x+2))`。

这些引理把 Z_χ 零点级数的三个区域（近/中/远）化为 `1/(1+|t−γ|)`、`1/(1+|γ|)`、
`T/γ²` 三种可和形式，并给出 dyadicIndex 只贡献 `O(1+log)` 的对数代价。

下一轮（R22）：用本模块 + 已有的 `sum_inv_one_add_abs_sub_le`/`sum_far_le`/`norm_Zchi_term_le`
组装 `zero_sum_growth_holds`，再经 `summable_of_sum_le` 与 `Real.tsum_le_of_sum_le` 完成终装。

## Round 140（目标 Lemma 3.4 第 22 轮：零点级数的对数估计）

新增 `lean/paper/src/Lemma34ZeroGrowth.lean`（本轮部分：3 条对数引理），并入 roots；
`lake build` 成功，0 error / 0 warning。

内容：

- `zeroGrowth_log_small_arg`：`log(d·(2^{dyadicIndex(T/2)}+2)) ≤ 2 log(NT)`
  （`d≤N`、`T≥2`；用 `2^{dyadicIndex(T/2)}≤T`）；
- `zeroGrowth_log_mid_arg`：`log(d·(|t|+2^{dyadicIndex(3T)}+2)) ≤ 4 log(NT)`
  （用 `2^{dyadicIndex(3T)}≤6T`、`|t|≤T`）；
- `zeroGrowth_log_far`：`(1+log(|t|+4))·(1+log(d(|t|+4))) ≤ 18·(log(NT)(1+logT))`。

这三条把三区求和中的 dyadic/对数因子统一到 `L = log(NT)·(1+logT)`，
是组装 `zero_sum_growth` 的最后一块积木。主定理（三区求和 + 可和性 + tsum 界）
将在下一轮写在本模块中（当前文件只含已完成并验证的对数引理，无 sorry）。

## Round 141（目标 Lemma 3.4 第 23 轮：`zero_sum_growth` 完成，(3.9) 无残余假设）

`lean/paper/src/Lemma34ZeroGrowth.lean` 补全并通过编译（0 error / 0 warning）：

- **`zero_sum_growth_holds`**：对任意零点枚举 `Z`，
  `∃ C ≥ 0, ∀ a b (0<a≤b), ∃ C_I ≥ 0, ∀ σ∈[a,b], ∀ t,
  ‖Z_χ(σ+it)‖ ≤ C_I·log(N(|t|+2))·(1+log(|t|+2))`——即 `Lemma34Residual.zero_sum_growth`
  字段的完整证明；
- **`lemma34_residual_holds`**：`Lemma34Residual χ Z` 的**无假设构造**（结构中唯一字段已证）；
- **`gchi_growth`**：**(3.9) 的无残余假设终装定理**——
  输入仅 `Lemma33Data χ Z`、`χ.Odd`、Euler 因子关系 `heuler`、`2≤N`，输出
  `‖g_χ(σ+it)‖ ≤ C_I·log(N(|t|+2))·(1+log(|t|+2))`。

证明结构：
1. 逐项 `norm_Zchi_term_le`；
2. 零点按 `|γ|<T/2`、`T/2≤|γ|<2T`、`|γ|≥2T` 三区分解（点态因子取自
   `Lemma34Region`，中/近区用 `sum_inv_one_add_abs_sub_le`，远区用 `sum_far_le`）；
3. 三区统一为 `L = log(NT)(1+logT)`（用本轮及上轮 3 条对数引理），有限和界
   `Σ_n ‖term_n‖ ≤ 1024·K·(C1+C2)·L` 对任意有限 `S` 一致；
4. `summable_of_sum_le` 得可和性，`norm_tsum_le_tsum_norm` + `Real.tsum_le_of_sum_le`
   得 `‖Z_χ‖` 界；
5. `gchi_growth_of_residual` 直接套用，得到无残余的 (3.9)。

**这意味着 Lemma 3.4 的三部分 (3.6)/(3.8)/(3.9) 全部完成**：
剩余假设只有论文引用的标准结果 `Lemma33Data`（(3.4) Mittag-Leffler + Stirling）与
Euler 因子关系 `heuler`，二者均已在 `docs/LEMMA34-STATUS.md` 逐条记录。

下一轮：更新 `docs/LEMMA34-STATUS.md` 验收表、`docs/REMAINING.md`、`lean/HANDOFF.md`，
把 (3.9) 状态改为「完成（条件于论文引用标准结果）」，并记录 (d) 围道平移的剩余部分。

## Round 142（目标 Lemma 3.4 第 24 轮：文档同步，(e) 完成）

按验收要求同步全部文档：

- `docs/LEMMA34-STATUS.md` 重写：结论先行（(3.6)/(3.8)/(3.9) 全部完成）、21 个模块清单、
  三条终装定理的显式假设、`zero_sum_growth` 由「唯一残余」改为「已证（R138–R141）」、
  (d) 围道平移的精确前置逐条记录、验收对照表更新（audit 755/753）；
- `docs/REMAINING.md` §二：Lemma 3.4 由「卡在零点计数」改为「已完成形式化」，
  列出终装定理名与证明路线，剩余假设只保留 `Lemma33Data`/`heuler`；
- `docs/SUMMARY.md`、`docs/FORMALIZATION.md`：状态表中 Lemma 3.4 由「未开始/未形式化」
  改为已完成，并从「Mathlib 缺失对象」清单中移除；
- `lean/HANDOFF.md` 新增 §11：Lemma 3.4 完成记录、终装定理、剩余假设、仍未做的 (d)；
- `sprint/交接-给下一个研究者.md`：更新 §6.3 的未做清单、新增 §6.8 完成记录，
  并更正「Lemma 3.4 仍是总瓶颈」的表述。

全部为文档改动，不动 Lean 源码；沿用上一次全量构建与审计结果（755/753，PASSED）。

## Round 143（目标 Lemma 3.4 第 24 轮续：`lean/paper/README.md` 诚实化重写）

`lean/paper/README.md` 原为早期版本（声称「22 条声明、不使用 GRH/L 函数/围道积分」），
与现状严重不符。本轮重写为真实状态：

- 规模：全量 build 通过、audit 755/753、越权公理 0、无 sorry；
- 已形式化：初等层、Lemma 7.2 链、**Lemma 3.4 链（21 模块，(3.6)/(3.8)/(3.9) 完成）**、
  GRH 以定理形式可用（`GRHAvailable.lean` + `grh-compact`）；
- 剩余假设：`Lemma33Data`（(3.4) Mittag-Leffler + Stirling，论文引用 [7]）与
  `heuler`（Euler 因子关系），指向 `docs/LEMMA34-STATUS.md`；
- 未形式化：Thm 3.1/3.2 围道平移（`PNQuadFormIdentity`/`KNVanishes` 仍为假设，
  精确前置见 STATUS §D）、Thm 6.1、Prop 7.4、无条件化、Prop 3.5 渐近形式、Thm 5.1。


## Round 144（(d) 围道平移：Mellin 平移层）

新增 `ContourShiftMellin.lean`、`ContourShiftGchi.lean`，全量 `lake build`（10038 jobs）+ 审计
（761 报告 / 759 声明，越权公理 0）通过。

### 已完成
- `mellinKernel_differentiableOn`：`s ↦ n^{-s}h(s)/(1+s)` 在 `Re s > 0` 全纯（`n ≥ 1`）；
- `norm_mellin_pow_le`：`‖n^{-(σ+it)}‖ ≤ 1`（`n ≥ 1`, `σ > 0`）；
- **`mellin_vertical_shift`**：`0 < a ≤ b`，`h` 全纯于 `Re s > 0` 且在带内 `‖h(σ+it)‖ ≤ C/(1+|t|)²`
  ⇒ `∫ n^{-(a+it)}h(a+it)/(1+a+it) = ∫ n^{-(b+it)}h(b+it)/(1+b+it)`；
- **`HlineOf` + `HlineOf_shift`**：论文的 `H(n)` 及其线无关性；
- `integrable_kernel_line`：`σ ≥ 0`、`‖h‖ ≤ C/(1+|t|)²` ⇒ `h(σ+it)/(1+σ+it)` 可积。

复用 `H0Seven12Shift.vertical_contour_shift`。细节与剩余项见 `docs/LEMMA34-STATUS.md` §三.D。

### 未做（精确前置）
1. `g_χ` 的平移：需 (3.9)+`h` 的 `(1+|t|)^{-4}` 衰减拼出 `(1+|t|)^{-2}`；
2. Euler 展开：`integral_tsum` + `summable_vonMangoldt_mul_chi` 范数可和性；
3. 二次型装配：`conj(PN s z)` 点态分解 + `Γ×Γ` Fubini；
4. 正交性桥：`odd_orthogonality`（`ZMod`）→ `charFactorNat`（`Nat.ModEq`/`Coprime`）。

### 陈述问题（必须先修）
`PNQuadFormIdentity` 现在是 `∀ h, quad h = quadForm M H …`，右端不依赖 `h`，而 P 块的 H 依赖 `h`；
正确量词是 `H : ContourFun → ℕ → ℂ`。不改它，把该命题当定理证没有意义。

## Round 145（(d) 第 1 步：`g_χ` 的围道平移）

`ContourShiftGchi.lean` 新增：
- `log_growth_le_quad`：`log(N(|t|+2))·(1+log(|t|+2)) ≤ 6N(1+|t|)²`（两次 `Real.log_le_self`）；
- **`gchi_mellin_shift`**：`0 < a ≤ b`、`g_χ` 在 `Re s > 0` 全纯、(3.9) 的增长界、`h` 的四次衰减
  `‖h(σ+it)‖ ≤ C_h(1+|t|)^{-4}` ⇒ `∫_t n^{-(a+it)}g_χh/(1+a+it) = ∫_t n^{-(b+it)}g_χh/(1+b+it)`。

证明就是把 (3.9) 的 `log(NT)(1+logT)` 与四次衰减相乘挤出 `(1+|t|)^{-2}`，再调用
`mellin_vertical_shift`。GRH 只出现在 `hgchi_hol` 这一个假设里。

全量 `lake build`（10038 jobs）+ 审计（764 报告 / 762 声明，越权公理 0）通过。

## Round 146（(d) 第 2 步：Euler 展开）

`ContourShiftEuler.lean` 新增，三块一次做完：
- 逐点：`gchi_eq_neg_tsum` 给出 `g_χ(c+it) = -Σ_n Λ(n)χ(n)n^{-(1/2+c+it)}`（`c > 1/2`）；
- 换序：`integral_tsum_of_summable_integral_norm`。两条输入：
  `integrable_eulerTerm`（每项可积，来自 `h` 的二次衰减）与
  `summable_integral_norm_eulerTerm`（`Σ_n ∫‖term‖ < ∞`，归约到 `Σ Λ(n)n^{-(1/2+c)}`，
  由新引理 `summable_vonMangoldt_rpow`：`Λ ≤ log ≤ n^ε/ε`）；
- 提出常数：`integral_const_mul`。

终装 **`gchi_line_expansion`**：
`∫_t g_χ(c+it)h(c+it)/(1+c+it) = -Σ_n Λ(n)χ(n) ∫_t n^{-(1/2+c+it)}h(c+it)/(1+c+it)`。

坑：本项目的 `lake build` 用 `autoImplicit false`，而 `lake env lean file.lean` 用默认
`autoImplicit true`——漏写 `{h : ℂ → ℂ}` 绑定在单文件检查里会被自动补成隐式变量而通过，
`lake build` 才报错。之后一律用 `lake build` 验证。

全量 `lake build`（10039 jobs）+ 审计（773 报告 / 771 声明，越权公理 0）通过。

## Round 147（(d) 封口：单槽功能 `Λ_χ(h)`）

新增 `ContourSingleSlot.lean`，全量 `lake build`（10041 jobs）+ 审计（788 报告 / 786 声明，越权公理 0）通过。

- `cpow_inv_half_add`：`(n^{1/2+s})⁻¹ = n^{-1/2}·n^{-s}`（`n ≥ 1`）；
- **`gchi_single_slot`**：
  `0 < α ≤ c`、`c > 1/2`、`g_χ` 在 `Re s>0` 全纯且满足 (3.9)、`h` 全纯 +
  四次衰减（打 `log(NT)(1+logT)`）+ 二次衰减 ⇒
  `∫_t g_χ(α+it)h(α+it)/(1+α+it) = -Σ_n Λ(n)χ(n)n^{-1/2}H(n)`，其中 `H(n)=HlineOf h α n`。

拼法三步：`gchi_mellin_shift`（`n=1`，α→c）+ `gchi_line_expansion`（c 上展开）+ `HlineOf_shift`（每个 `n^{-s}` 从 c 回 α）。

## Round 148（(d) 第 3 步：正交性桥 + 二次型装配；`Γ×Γ` Fubini 被消掉）

新增 `ContourQuadForm.lean`，接入 lakefile 并通过全量构建与审计。

- `chi_eq_zero_of_not_isUnit`、`chi_conj_eq_inv`、`odd_indicator_eq_projector`；
- `charFactorNat_eq_ite`：`charFactorNat` = 两个 `ZMod` 指示函数之差（`n` 为单位时；
  非单位时两侧同为 0，需单独处理，否则 `[n=m]` 会误判）；
- **`charFactorNat_eq_charAverage`**：`charFactorNat N m n = (2/φ)Σ_{χ odd} χ(m)conj χ(n)`，
  由 `odd_orthogonality` 搬运（`conj χ(n) = χ(n⁻¹)` 在单位上成立）；
- `charSum_sq_eq_doubleSum`：平方模展开 + 有限换序 + 字符平均，得
  `(2/φ)Σ_{χ odd}‖Σ a_n χ(n)‖² = Σ_{m,n} a_m conj(a_n) charFactorNat N m n`；
- `slotCoeff_mul_conj`（用 `Real.sqrt_mul`）、`charSum_sq_eq_quadForm`、`P_block_eq_quadForm`。

**方法论要点**：原计划的「`Γ×Γ` 4 个线对的 Fubini」不需要做——单槽封口已把围道积分求成
离散级数，双围道二次型退化为有限双和，只需 `Finset.sum_comm`。先封口再装配省掉了整层测度论。

**仍未做**：`H` 的带限截断（`n > e^Ξ ⇒ HlineOf h α n = 0`）、`Γ_N` 两线组合、
`PNQuadFormIdentity` 的量词修正（见 `docs/LEMMA34-STATUS.md` §三.D.5）。

## Round 149（(d) 收尾：带限截断、两线组合、`PNQuadFormIdentity` 量词）

新增 `ContourTruncation.lean`，并修改 `Operator.lean` 的签名。

### 带限截断
- `HlineOf_eq_Hweighted`：`HlineOf h σ n = Hweighted σ (t ↦ h(σ+it)) n`（`rfl`）；
- **`HlineOf_eq_zero_of_band`**：`t ↦ h(σ+it)` 可积 + `FourierSupported Ξ`、`σ > -1`、
  `e^Ξ < n` ⇒ `HlineOf h σ n = 0`。直接调用 `Hweighted_eq_zero_of_integrable`，
  即论文用 `1/(1+s) = ∫_0^∞ e^{-u(1+s)}du` 把权重吸收进 Laplace 变量、再用 `u ≥ 0`
  把频率往正方向推的那一步；
- `tsum_eq_sum_Icc_of_zero`：支撑有限 ⇒ `∑' = ∑_{n=1}^M`，**不需要可和性**；
- `gchi_single_slot_finite`：单线公式截断到 `M`。

### 两线组合
- `HcontourOf h α β n = HlineOf h α n + HlineOf h β n`；
- `HcontourOf_eq_zero`：两线同带宽 ⇒ 整条 `Γ_N` 上消失；
- **`gchi_contour_finite`**：`∫_α + ∫_β = -∑_{n≤M} Λ(n)χ(n)n^{-1/2} HcontourOf h α β n`。
  两线共用 `min α β ≤ Re s ≤ c` 上的一条 (3.9)（用 `min_le_left/right` 缩到各支），
  避免重复假设；
- `cpow_neg_half_eq_inv_sqrt` + `P_block_contour_eq_quadForm`：端到端
  「两线积分 → 字符平均 → `quadForm M (HcontourOf h α β) (charFactorNat N)`」。

### `PNQuadFormIdentity` 量词
改为 `H : ContourFun → ℕ → ℂ`，即 `∀ h, quad h = quadForm M (H h) (charFactorNat N)`。
旧版 `H : ℕ → ℂ` 使右端与 `h` 无关而左端是 `h` 的二次型，命题对任何非退化轮廓功能为假。
`PN_collapse`、`T_quadForm_vanishes` 同步改为 `H h m`；仓库内无其它使用者。

### 坑
`n^{-1/2} = (√n)⁻¹` 在 Lean 里不能直接 `rw`：`norm_num`/`push_cast` 会把
`↑(-(1/2))` 正规化成 `-(↑(1/2))`，与 `Complex.ofReal_cpow` 的模式不匹配。
必须显式写 `Complex.ofReal (-(1/2:ℝ))` 并先 `rw [Complex.ofReal_neg]`。

## Round 150（带限测试函数类、K 块对象、D 块的接口边界）

两项交付、一项边界说明。全量 `lake build`（10044 jobs）+ 审计（806 报告 / 804 声明，越权公理 0）通过。

### `BandTest.lean`：带限的全纯测试函数类

取 `Ψ` 光滑紧支、支撑在 `bandRadius Ξ = Ξ/(2π)` 内，令

```lean
noncomputable def holBand (Ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ ξ, Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s)
```

- `holBand_line_eq_fourierInv`：竖线限制 `holBand Ψ (σ+it)` 是 `𝓕⁻ (ξ ↦ Ψ ξ e^{2πξσ})`；
- `holBand_integrable_line`：该限制可积（`HasCompactSupport.toSchwartzMap` + `integrable_fourierInv`）；
- `holBand_fourierSupported_line`：频率支撑在 `[-Ξ, Ξ]`（`fourierSupported_fourierInv`）；
- **`holBand_differentiableAt`**：`holBand Ψ` 整函数。用
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`，主导函数
  `2π|ξ|‖Ψ ξ‖exp(2π|ξ|(‖s₀‖+1))`（连续紧支 ⇒ 可积）；
- **`holBand_HlineOf_eq_zero`**：`e^Ξ < n ⇒ HlineOf (holBand Ψ) α n = 0`。

这样 `ContourTruncation.HlineOf_eq_zero_of_band` 的两条假设（可积、带限）对具体全纯类**被证明**，
不再是假设。

**约定坑**：`lineFourier` 用 `e^{-iηt}`，Mathlib 的 `𝓕` 用 `e^{-2πiηt}`，所以密度必须支撑在
`bandRadius Ξ = Ξ/(2π)` 内。若按 `Ξ` 写会得到**错误方向**的不等式（`|η| > Ξ ⇏ |η/(2π)| > Ξ`），
这一点在草稿里踩过一次。

### `KModel.lean`：K 块的具体对象

```lean
noncomputable def KN (N : ℕ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * SN N (s + z) * Kminus s z      -- 论文 (2.11)
noncomputable def KquadForm (N) [NeZero N] (α β : ℝ) (h : ContourFun) : ℂ :=
  TquadForm N (fun s z => KN N s z) α β h
```

`KN_comm`（对称性）、`KquadForm_vanishes_iff`。于是 `Operator.KNVanishes` 从「关于任意泛函的
断言」变成「关于具体 `KquadForm` 的断言」。已有输入：`Kminus`、`Kminus_comm`、Lemma 4.1
`KBlock.signed_sum_eq_Kminus`（由 `beta_identity_first/second/third` 合成）。

### D 侧：论文层面已证，缺接口（未改代码）

`H0Seven12Diag.seven5_double_contour_eq` 已证 `doubleContourDN N Φ σ = Ddiag N Φ`
（论文 Lemma 7.2，窗口类，无未证假设）。`T_quadForm_vanishes` 的 `hD` 是 `ContourFun`
接口（带 `conj`、两线、任意 `H`），把两者对齐需要共轭约定 + 两线相加 + `H(n)` 与
`mellin Φ` 的识别，属接口重构；重构前 `hD` 只能留作假设。

### K 侧：定理 3.2 未证

`K_N` 现在有定义，但「K 块在带限数据上消失」（论文 Theorem 3.2）需要把 `K_N` 沿 `Γ_N`
的双围道积分化为三条 Beta 积分之和并证其为零，依赖 Prop 4.4/4.5 的模型延拓。这是论文的
K 块黑箱，未形式化。

## Round 151（D 侧接口重构 A 案第 1 层：`ContourDBlock.lean`）

全量 `lake build`（9172 jobs，增量）+ 审计通过。

### 决策：A 案，不选 B

被问到「保留 `T_quadForm_vanishes` 抽象形式 + 新增 `ContourFun` 版 D 恒等式」还是
「直接把 `T_quadForm_vanishes` 改成 `doubleContourDN`/`Ddiag` 表述」。选 A，理由：

1. `doubleContourDN` 要求 `Φ` 是 `C⁷` 且紧支撑在 `(1/3+r, 2/3-r)`；带限类 `holBand`
   是整函数、无紧支撑。B 会把 Corollary 3.3 锁死在紧支撑实窗口上，**打坏 Round 150**。
2. `TquadForm` 的核把 `P`/`D`/`K` 焊在 `kernel` 里，`quadD` 写不成
   `TquadForm N (fun s z => -DN N (s+z))`；拆开要 Prop 5.3 的可积性。B 消不掉这个桥，
   只把义务从「显式假设」搬到「定义层等式」，审计干净度反而变差。
3. 归一化不同：`doubleContourDN` 无 Hardy 权、带 `N^{s+z}`。

补充事实：`T_quadForm_vanishes` / `PN_collapse` 在仓库里唯一的引用点是
`audit_all.lean` 的 `#print axioms`，没有真实下游调用，所以这个选择完全按语义定。

### `ContourDBlock.lean`：D 块的围道语言

```lean
noncomputable def Dkernel (N : ℕ) (s z : ℂ) : ℂ :=
  -DN N (s + z) / ((1 + s) * (1 + z))            -- 与 Operator.kernel 同归一化

noncomputable def Dapply (N) (α β : ℝ) (s : ℂ) (h : ContourFun) : ℂ := ...
noncomputable def DquadForm (N) (α β : ℝ) (h : ContourFun) : ℂ := ...   -- hD 的 quadD 实例
noncomputable def Dbilinear (N) (σ : ℝ) (g₁ g₂ : ℝ → ℂ) : ℂ := ...     -- 无外层共轭
```

- `diagCoeff_cast`：`diagCoeff N n` 的 `ℂ` 形式即 `Λ(n)²[n 与 N 互素]`；
- `Dkernel_eq_tsum`：`DN_eq_tsum_nat` 提进 Hardy 权（`tsum_neg` + `tsum_mul_right`）；
- **`Dkernel_mul_window`**：取 `h(t) = (1+σ+it)N^{σ+it}mellinΦ(σ+it)`，逐点吸收权与
  `N^{s+z}`，D 核被积式 `= -diagIntegrand N Φ σ p`。证明用 `div_mul_eq_mul_div` ×2 +
  `div_eq_iff` 显式消分母（`field_simp` 在这里会把 `I*p` 归一成 `p*I`，与假设形状不匹配，
  踩过一次）；
- **`Dbilinear_eq_neg_doubleContourDN`**：`Dbilinear = -(2π)²·doubleContourDN`；
- **`Dbilinear_eq_diag`**：接 `seven5_double_contour_eq` ⇒ `= -(2π)² Ddiag`；
- **`Dbilinear_eq_diagSum`**：`= -∑_n Λ(n)²/n·(2πΦ(n/N))²`，即 `H(n)=2πΦ(n/N)` 时的 `hD` 右端。

### 还差什么（第 2 层）

`DquadForm` 对外层积分取共轭，`Dbilinear` 不取。对齐需要竖线对称性
`conj ∫ n^{-s}h = ∫ n^{-conj s}h`（实数据窗口成立，但形式上是真假设），外加 `H(n)` 的
一般识别。这一步做完，`hD` 就从假设变成定理。Dirichlet 展开、权吸收、与 Lemma 7.2 的
对接本轮已无条件闭合。

已知坑：`Complex.cpow_add` 的签名是 `(y z : ℂ) → x ≠ 0 → x^(y+z) = x^y x^z`（`x` 隐式），
写成 `Complex.cpow_add hNc` 会报 type mismatch；且 `rw` 会连带重写 `N^(σ+it)` 这种内层和，
所以本轮改成先 `have key : <具体形状> := Complex.cpow_add _ _ hNc` 再 `rw [key]`。

## Round 152（D 侧第 2 层第 1 步 + 一个解析 bug 的修正）

全量 `lake build` + 审计通过。

### 先修 bug：`∫ f + ∫ g` 不是两个积分

```lean
  ∫ t : ℝ, kernel … * h.1 t
    + ∫ t : ℝ, kernel … * h.2 t
```

Lean 把它解析成 `∫ t, (kernel … * h.1 t + ∫ t', …)`——`∫` 的 body 向右贪婪，所以是
**一个积分**，被加的第二项在 `t` 上是常数。`Operator.Tapply`/`TquadForm`/`Papply` 三处
（以及 Round 151 新写的 `Dapply`/`DquadForm`）都中招，即此前「两线围道」其实不是两线之和。

为什么一直没暴露：这些对象只出现在假设里（`hD`、`hadd`、`KNVanishes`），没有任何已证定理
依赖它们的取值。已全部加显式括号修正，并在 `ContourDMirror` 里用
`example … : TquadForm N K α β h = (∫ …) + (∫ …) := rfl` 钉住。

注意这**不是**等价变形：`∫ t, (f t + c)` 与 `∫ f + c` 在无穷测度上不能随便换
（`integral_add` 要求两个函数都可积，常数函数在 `volume` 上不可积）。

### `ContourDMirror.lean`：`D` 作用的 Dirichlet 展开

- `HlineAt`（`H_σ(n)`）、`HcontourAt`（两线之和）、`HlineAt_eq_HlineOf`（`rfl`）；
- `MirrorContour`：论文 `Γ_N` 的配对 `h.2 = conj ∘ h.1`；
- `RealContour`：线泛函取实值的测试类；
- `Dkernel_mul_eq_tsum_gen`：`D_N(s+z)=Σ_n Λ²n^{-1-s-z}`，拆成 `n^{-(1+s)}·n^{-z}`
  （`n=0` 时系数为零，单独消掉）；
- `norm_dLineTerm_le`：`≤ (C/‖1+s‖)·Λ(n)²n^{-1-Re s}·(1+|t|)^{-2}`，用 `n^{-σ}≤1`（需 `σ≥0`）；
- `integrable_dLineTerm` / `summable_integral_norm_dLineTerm` / `summable_integral_dLineTerm`；
- **`Dapply_line_eq_tsum`**：`∫_t D_N(s,σ+it)g(t)dt = -Σ_n Λ(n)²[n⊥N]n^{-(1+s)}/(1+s)·H_σ(n)`；
- **`Dapply_eq_tsum`**：两线合并，`H = HcontourAt h α β`。

全部无条件：换序用 `integral_tsum_of_summable_integral_norm`，主导项来自数据二次衰减 +
`Σ Λ(n)²n^{-1-σ}` 收敛（`summable_DNmajorant`）。

### 剩余（第 2 层最后一步）

外层 `conj` 的换序。展开后得到

```
DquadForm = -Σ_n Λ(n)²/n · conj(H(n)) · conj(H′(n)),   H′ = H(conj ∘ h)
```

要把 `conj(H′)` 收成 `conj(H)`（从而得到 `hD` 的右端 `Σ Λ²/n·H·conj H`）需要
`RealContour`。**推导确认：镜像配对本身不蕴含实值性**——它只决定第二线取共轭数据，
不决定线泛函实。这是下一轮唯一要做的事。

已知坑：`Summable.tsum_add` 是这个 mathlib 快照里的实际名字（`tsum_add` 只有
`ENNReal.tsum_add`）；用 `← hα.tsum_add hβ` 时需要 summand 完全一致，所以先证
逐项等式 `hterm` 再用 `Summable.congr` 搬运可和性。

## Round 153（D 侧第 2 层收尾：外层共轭做完；`RealContour` 被证伪）

全量 `lake build` + 审计通过（836 报告 / 834 声明，越权公理 0）。

### ① 外层共轭：完成，无条件

`ContourDMirror.lean` 追加：

- `dSummand`、`Dapply_eq_tsum_summand`；
- `dOuterTerm` + `norm_dOuterTerm_le` + `continuous_dOuterTerm` + `integrable_dOuterTerm`
  + `summable_integral_norm_dOuterTerm` + `summable_integral_dOuterTerm`；
- **`integral_conj_cpow_eq`**：`∫ conj(n^{-(1+σ+iτ)})g/conj(1+σ+iτ) = n⁻¹·conj(H_σ(conj∘g))`
  （关键：`conj(n^{-(1+s)}) = n⁻¹conj(n^{-s})`，`n⁻¹` 是实的）；
- `integral_dOuterTerm_eq`、**`DquadForm_eq_tsum`**：

  `DquadForm N α β h = -∑' n, Λ(n)²/n · conj(H(n)) · conj(H'(n))`

  （`H = HcontourAt`，`H' = HconjAt = H(conj∘h)`）；以及
- **`Dblock_eq_diagSum`**：在 `RealContour`（`conj H' = H`）下
  `-DquadForm = ∑' n Λ(n)²/n · H(n) · conj(H(n))`——正是 `hD` 的右端。

### ② `RealContour` 在自然窗口类上是**假**的（不是「没做完」）

取论文数据 `g_σ(t) = (1+σ+it)N^{σ+it}mellinΦ(σ+it)`、`Φ` 实：

```
H_σ(g)(n)            = 2πΦ(n/N)                                       （Mellin 反演，实）
conj(H_σ(conj∘g))(n) = ∫_t n^{-σ+it}N^{σ+it}mellinΦ(σ+it)·(1+σ+it)/(1+σ-it) dt
```

第二式比第一式多一个相位 `(1+σ+it)/(1+σ-it) = e^{2i·arctan(t/(1+σ))}`，只在 `t=0` 为 1。
所以 `conj(H') ≠ H`，`RealContour` 不成立。

根因是约定：论文的二次型是 `∫∫ K(s,z)h(s)conj(h(z))`（第二槽取 `h` 的共轭），
而 `TquadForm` 等于它的**共轭**；两者只在 `h` 实时一致。于是 D 块的真实值是
`-∑Λ²/n·(conj H)²`，不是 `-∑Λ²/n·|H|²`。

修法二选一（都需要拍板，因为都动定义）：
1. 第二槽改成 `conj h` 且权取 `1/(1+conj z)`；
2. `hD` 右端改成 `∑Λ²/n·conj(H)conj(H')`，P 块同步改。

在拍板前 `RealContour` 只是一个显式类（不假设非空），`hD` 仍为假设。

### 本轮踩的坑

- `RCLike.norm_conj`（不是 `Complex.norm_conj` / `norm_conj`）；
- `simp only [hpt]`（`hpt : ∀ τ, f τ = g τ`）能改写积分内部的逐点表达式，但目标里的
  被积函数若是**折叠**的 `dOuterTerm … a`，要先 `unfold dOuterTerm`；
- `funext hpt` 得到的是函数等式，`rw` 无法匹配 `∫ τ, f τ`，要用 `integral_congr_ae`。

## Round 154（约定改为 `conj z`；`hD` 成为定理）

按 Round 153 的方案 1 执行。全量 `lake build`（10046 jobs）+ 审计（843 报告 / 841 声明，越权公理 0）通过。

### 约定改动

`Operator.kernel` 第二槽改为论文的 `z`，核写 `E_N(s, conj z)/((1+s)(1+conj z))`；
`ContourDBlock` 新增 `DkernelC`，`Dapply`/`DquadForm` 改用它（`Dkernel` 保留给
Lemma 7.2 / `Dbilinear`）。无已证定理依赖 `kernel`/`Tapply`/`TquadForm` 的取值，
改动无外溢。

### `ContourDMirror.lean`（重写为新约定）

- `KAt` / `KcontourAt`：`K_σ(n) = conj(H_σ(conj∘g)(n))` 与两线之和；
- **`integral_conj_line_eq`**：`∫ n^{-conj(σ+it)}g/(1+conj(σ+it)) = K_σ(n)`；
- `Dapply_line_eq_tsum` / `Dapply_eq_tsum`：`Dapply = Σ_n -(Λ²n^{-(1+s)}/(1+s))·K(n)`；
- **`DquadForm_eq_tsum`**：`DquadForm = -∑'_n Λ(n)²/n · K(n)·conj(K(n))`——**模方，无实值假设**；
- `integrable_conj` / `FourierSupported_conj` / `KAt_eq_zero_of_band` / `KcontourAt_eq_zero_of_band`；
- **`hD_of_band`**、**`hD_holds`**（形状即 `T_quadForm_vanishes` 的 `hD`）。

`RealContour` 删除；`MirrorContour` 保留为注释性定义。

### 本轮踩的坑

- `Complex.conj_cpow` 的方向是 `conj x ^ n = conj (x ^ conj n)` 且带前提 `x.arg ≠ π`，
  要用 `Complex.arg_ofReal_of_nonneg` 消前提；写成 `simp [Complex.conj_cpow]` 不会动；
- `Complex.exp_conj : exp (conj x) = conj (exp x)`（反向）；
- `Integrable.mono'` 这个快照里的版本是「实值控制函数」版（`g : α → ℝ`），
  `integrable_conj` 要用 `hg.norm` 作控制函数，不是 `hg`；
- `((−ξ) : ℂ)` 与 `−(ξ : ℂ)` **不** defeq（`Complex.ofReal_neg` 是定理），
  `FourierSupported_conj` 里要么两边统一写法，要么 `simp only [Complex.ofReal_neg]`；
- `integral_congr_ae (Eventually.of_forall (fun t => by …))` 的目标是被 beta 展开的
  `(fun t => …) t`，要先 `simp only []`；
- `map_zero` 与 `ArithmeticFunction.map_zero` 歧义，统一用 `simp`。
## Round 155（目标 1-6 第 1 轮：P 块接口 `PquadForm`）

新增 `lean/paper/src/ContourPBlock.lean`（已入 roots，编译 0 error / 0 warning）：

- **`BandContour`**：带限围道类，打包频率剖面 `Ψ`（光滑、紧支撑、带内支撑）、
  两条竖线是 `holBand Ψ` 的限制、条带上的 Schwartz 衰减、以及共轭线泛函 `KcontourAt` 的界；
- `BandContour.continuous_line1/2`、`decay_line1/2`、`Kband`、`Hzero_alpha/beta`；
- **`Pslot`**：`Λ_χ = ∫_α g_χ h/(1+s) + ∫_β g_χ h/(1+s)`（两线 `g_χ` 围道泛函）；
- **`PquadForm`**：P 块二次型 `(2/φ) Σ_{χ odd} |Λ_χ|²`；
- **`PquadForm_eq_quadForm`**：在 `BandContour` 上
  `PquadForm N α β h = quadForm M (fun n => HcontourAt h α β n) (charFactorNat N)`。

这是 D 块 `hD_holds` 的 P 块对应物；它把 `P_block_contour_eq_quadForm` 包装成可
填入 `PN_collapse` 的 `quad`/`H` 槽的形式。

（下一步：把 P 块结果与 `hD_holds` 一起写进类限制版装配骨架，并修正
`PNQuadFormIdentity` 的 ∀h 量词接口；随后处理 `hadd`。）

## Round 156（目标 1-6 第 2 轮：类限制装配骨架，(d) 量词接口修正）

新增 `lean/paper/src/ContourAssembly.lean`（编译 0 error / 0 warning）：

- **`PNQuadFormIdentity_on_band`**：`BandContour` 上的 P 块恒等式
  （`quadP := PquadForm`、`H := fun h n => HcontourAt h α β n`），即 `PNQuadFormIdentity`
  的类限制版；
- **`PN_collapse_on_band`**：带限类上的定理 3.1（P 块二次型 = 互素对角和）；
- **`hD_on_band`**：带限类上的 D 块恒等式（`hD` 假设作为定理）；
- **`T_quad_zero_on_band`**：类限制版推论 3.3，把 K 块消失与二次型可加性作为显式
  类限制假设；P/D 两块已代入具体泛函。

同时给 `BandContour` 增加 `Hreal` 字段（`HcontourAt = KcontourAt`，即论文中 `H(n)`
为实的条件），这是 P 块（`HcontourAt`）与 D 块（`KcontourAt`）能相消的前提。

这一步修正了 `Operator` 中 `hshift`/`hD` 的 ∀h 量词接口问题：任意 `ContourFun` 上
这些恒等式为假，现在改为类限制陈述。

（下一步：item 3 `hadd`——把 `TquadForm` 对核的可加性证成定理；再 item 4 K 块。）

## Round 157（目标 1-6 第 3 轮：任意核的两线作用与可加性，item 3 基础层）

新增 `lean/paper/src/ContourKernel.lean`（编译 0 error / 0 warning）：

- **`TapplyKernel K`**：任意核 `K : ℂ→ℂ→ℂ` 在两线围道上的作用
  `Σ_σ ∫ K s (onLine σ t) h_σ t`；
- **`TquadFormKernel K`**：对应的二次型；
- `Tapply_eq_kernel` / `TquadForm_eq_kernel`：`Operator.Tapply/TquadForm` 就是
  `T_N` 核的这两个对象（rfl）；
- **`KernelIntegrable K α β h`**：可积性打包（内层两线逐点可积 + 外层配对可积），
  即 Li–Liu Prop 5.3 的输入；
- **`TapplyKernel_add/sub`**：内层积分对核的加/减线性；
- **`TquadFormKernel_add`**：二次型对核的加法可加性（在 `KernelIntegrable` 下），
  这是 `hadd` 的核心代数步骤。

（下一步：加 `TquadFormKernel_sub`；把 `T_N` 核拆成 P/D/K 三块并逐块给出
`KernelIntegrable` 与块二次型识别，完成 `hadd`。）

## Round 158（目标 1-6 第 4 轮：核三块分解与 `hadd` 定理，item 3 核心）

**约定修正**：`Operator.kernel` 的 P 槽从 `PN N s (conj z)` 改为 `PN N s z`——
按论文 `P_N(s, conj z) = (2/φ)Σ g_χ(s) conj(g_χ(z))`，`PN` 已把 `conj` 内置在第二变量，
因此第二槽是论文的 `z` 时 P 槽应直接写 `PN N s z`（D 槽 `DN(s+conj z)`、K 槽
`K s (conj z)` 不变）。无已证定理依赖 `kernel`/`Tapply`/`TquadForm` 的取值，改动无外溢。

新增 `lean/paper/src/ContourKernelBlocks.lean`（编译 0 error / 0 warning）：

- `Pkernel`、`Kkernel`（D 块已有 `DkernelC`），并证明**逐点拆分**
  `kernel N KN = Pkernel + DkernelC + Kkernel`；
- `KquadFormBlock := TquadFormKernel Kkernel`；
- `KernelIntegrable.add`：可积性包对加法封闭；
- **`hadd_holds`**：在三个块各自的 `KernelIntegrable`（Li–Liu Prop 5.3 输入）下，
  `TquadForm N KN = TquadFormKernel Pkernel + DquadForm + KquadFormBlock`。

即 `hadd` 的代数部分已完成；剩余的是三个块的 `KernelIntegrable` 的解析估计（Prop 5.3），
以及 P 块 `TquadFormKernel Pkernel = PquadForm` 的 Fubini 识别。

## Round 159（文档同步：(d) 围道平移状态、审计计数与模块清单）

纯文档改动：不动 Lean 源码，不重跑 `lake build` / `audit_all.py`（审计数字沿用 Round 158 后的实测 864 reports / 861 declarations，越权公理 0）。

- `docs/LEMMA34-STATUS.md`：§三.D 标题由「仍未形式化」改为「部分形式化（截至 Round 158）」；§四验收表更新——模块清单补入全部 (d) 围道模块（`ContourShiftMellin/Gchi/Euler`、`ContourSingleSlot`、`ContourQuadForm`、`ContourTruncation`、`ContourDBlock`、`ContourDMirror`、`ContourPBlock`、`ContourAssembly`、`ContourKernel`、`ContourKernelBlocks`、`BandTest`、`KModel`），audit 由 755/753 改为 864/861；(d) 行如实写明：P 块围道求值与类限制接口已证、D 块 `hD` 已是定理、`hadd` 代数部分已证但条件依赖 `KernelIntegrable`、K 块 `KNVanishes` 仍为假设、最终无条件装配未完成。
- `lean/HANDOFF.md`：§12 标题由「Rounds 143–151」改为「Rounds 143–158」；新增 §12.4 记录 Rounds 155–158（`ContourPBlock`、`ContourAssembly`、`ContourKernel`/`ContourKernelBlocks`、`Operator.kernel` 的 P 槽约定修正 `PN N s z`）与四条剩余缺口。
- `docs/REMAINING.md`：§二末段更新 Thm 3.1/3.2 围道平移的部分进展（P/D 块与类限制装配）与剩余项（K 块、最终装配），指向 `docs/LEMMA34-STATUS.md` §三.D。
- `lean/paper/README.md`：「What is not formalized」的围道平移段改为部分形式化状态（D 块 `hD` 定理、P 块求值、类限制装配；剩余四项），审计计数改为 864/861。

## Round 160（目标 1-6 第 5 轮：最终装配骨架与 `KernelIntegrable` 精确化）

新增 `lean/paper/src/ContourFinal.lean`（编译 0 error / 0 warning）：

- **`T_N_quadForm_vanishes_on_band`**：类限制版推论 3.3 的最终装配——
  `∀ h, BandContour ... h → TquadForm N KN α β h = 0`；
  证明 = `hadd_holds`（三块拆分）+ P 块塌缩（`PN_collapse_on_band`）+ D 块恒等式
  （`hD_on_band`）+ `BandContour.Hreal`（两个对角和相消）+ K 块消失；
- 剩余输入以显式类限制假设列出：三个块的 `KernelIntegrable`（Prop 5.3）、
  `TquadFormKernel Pkernel = PquadForm`（P 块 Fubini 识别）、`KquadFormBlock = 0`（定理 3.2）。

同时把 `KernelIntegrable` 从 `∀ s : ℂ` 的强形式改为只对两条线基点量化（原形式对 D 核
在 Re s≤0 不成立），并同步更新 `TquadFormKernel_add` 与 `KernelIntegrable.add` 的证明。

（下一步：item 4 K 块；以及 P 块 Fubini 识别/各块可积性的逐步补证。）

## Round 161（目标 1-6 第 6 轮：D 块可积性证毕；K 模型空洞性核查）

**已完成（新模块，0 error / 0 warning）**：

- `lean/paper/src/ContourIntegrableD.lean`：**`KernelIntegrable (fun s z => DkernelC N s z) α β h`
  的完整 6 组件证明**（`kernelIntegrable_DkernelC` / `kernelIntegrable_DkernelC_forall`），
  即 D 块的 Li–Liu Prop 5.3 型可积性已无条件成立（用 `norm_DN_le`、`DNmajorant`、
  `continuous_tsum`、`Dapply_eq_tsum` 与 `Integrable.mono'∏）；
- `ContourFinal.T_N_quadForm_vanishes_on_band_D`：最终装配中 D 块可积性已换成定理，
  只剩 P/K 可积性、P 块 Fubini 识别与定理 3.2 三个显式输入；
- `lean/paper/src/KModelVacuity.lean`：**K 模型空洞性证据**——`SN` 在 `Re w ≤ 1` 不可和
  （`singularSeries ≥ 2C₂`），故 `tsum` 取 0，`KN`/`Kkernel` 在围道上恒为 0；
  `SN_eq_zero_of_re_le_one`、`KN_eq_zero_of_re_le_one`、`Kkernel_eq_zero_on_contour`。
  这不是定理 3.2，禁止据此关闭 `hKvan`（详见 `docs/LEMMA34-STATUS.md` §D.14）。

**K 块核查结论**（独立调查，已写入 STATUS §D.14）：论文 Thm 3.2 证明是 sketch，第三 Beta 项
在混合围道上无法得到两个尺度都 ≥ e^Ξ 的表示，N²/2 阈值推导未复现；忠实形式化需先补
K 模型解析延拓（KminusG/SNc/KNc）与 Prop 4.4 的 (2.11)=(2.12) 恒等式。

## Round 162（目标 1-6 第 7 轮：P 块 Fubini 识别证毕，最终装配再卸两个输入）

- `ContourPIdent.lean`：**`TquadFormKernel Pkernel h = PquadForm (conjContour h)`**（一般 h，
  仅需两线 `gchi·conj(h)/(1+s)` 可积）——正确的 Fubini 恒等式；
- `ContourPIdentBand.lean`：从 `BandContour` + (3.9) 增长界**推出两个线可积性**
  （`integrable_gchi_mul_conj_line_alpha/beta`），并证明实值线数据（`hreal`）下
  `TquadFormKernel Pkernel h = PquadForm h`；
- `BandContour` 增加 `lineReal` 字段（论文的实窗口情形）；
- `ContourFinal.T_N_quadForm_vanishes_on_band_PD`：最终装配中 **D 块可积性**与
  **P 块 Fubini 识别**都已换成定理，只剩 `hIntP`（P 块 `KernelIntegrable`）、
  `hIntK`（K 块可积性）与 `hKvan`（定理 3.2）三个输入。

下一步：P 块 `KernelIntegrable`（已有线可积性，补 PN 核的逐点界/外层可积性），然后 K 块。

## Round 163（目标 1-6 第 8 轮：K 模型解析延拓 + Prop 4.4 形式化）

新增 `lean/paper/src/KModelContinuation.lean`（0 error / 0 warning，已验证）：

- 定义 `KminusG`（Γ-商延拓）、`SNc = 𝔖(N)ζ(w)P_N(w)`、`KNc`、`KNc212`；
- `SN_eq_SNc`（`Re w>1`，即 `SN` 与 Euler 乘积一致）；
- `KminusG_eq_Kminus`（Beta 收敛域 `Re s,Re z<1/2`）；
- **`KminusG_Gamma_factorization`（Li–Liu (4.4)）**；
- **`KNc_eq_212`（Prop 4.4 的 (2.11)=(2.12) 恒等式）**，及 `KNc_eq_KNc212`；
- `betaRegion_disjoint`：Beta 收敛域与 Euler 乘积收敛域不相交的诚实障碍。

这闭合了仓库中长期未做的 (2.12) 恒等式黑箱（docs/SUMMARY.md 相应行已更新），
并为定理 3.2 的忠实形式化提供了正确对象 `KNc`（而非在围道上空洞为零的 `KN`）。

定理 3.2 本身仍未证（论文证明有第三 Beta 项障碍），`hKvan` 保持显式假设。

## Round 164（目标 1-6 第 9 轮：P 块 KernelIntegrable 证毕，最终装配只剩 K 块）

- `lean/paper/src/ContourIntegrableP.lean`：**`kernelIntegrable_Pkernel` / `_forall`**——
  P 块 `KernelIntegrable` 的完整 6 组件证明（用 (3.9) 增长界 + 二次衰减 + 有限 χ 和；
  0 error / 0 warning；与 `ContourPIdentBand` 的同名辅助引理已改名避免冲突）；
- `ContourFinal.T_N_quadForm_vanishes_on_band_PDI`：最终装配中 **D 块可积性、P 块可积性、
  P 块 Fubini 识别**全部换成定理，仅剩 `hIntK`（K 块可积性）与 `hKvan`（定理 3.2）两个输入。

至此任务 1、2、5 与任务 3 的 P/D 部分全部完成；任务 3 只剩 K 块可积性，任务 4（K 块消失）
仍是数学上未闭合的开放问题（详见 STATUS §D.14 与 Round 163 的延拓工作）。

## Round 165（目标 1-6 第 10 轮：实数尺度带限消失，K 块基础工具）

- 新增 `lean/paper/src/BandVanishingReal.lean`（0 error / 0 warning，含 warningAsError 检查）：
  **`Hweighted_real_eq_zero`**——把带限加权消失从自然尺度 `n` 推广到正实尺度 `A`：
  `∫ A^{-(σ+it)} g(t)/(1+σ+it) dt = 0`（`A ≥ e^Ξ`，`g` 可积且频率支撑在 `[-Ξ,Ξ]`）；
  以及 `A = x·n`、两线 `HcontourWeightedReal` 版本。这是定理 3.2 三 Beta 项分析（P3）的基础工具。

下一步：K 块混合围道 + 三 Beta 项表示（等待 thm32 数学分析结果）。

## Round 166（目标 1-6 第 11 轮：K 块状态报告与文档纠错）

- 新增 `docs/K-BLOCK-STATUS.md`：K 块（定理 3.2）的完整状态报告——已形式化清单
  （Lemma 4.1、Beta 恒等式、Euler 乘积、`KModelContinuation` 的延拓与 Prop 4.4、
  `BandVanishingReal`）、两个陷阱（当前 `KN` 在围道上空洞为零；论文第三 Beta 项未闭合）、
  P4–P6 建议路线与验收边界。
- 修正 `docs/REMAINING.md` §四：删去「Mathlib 没有 Γ 倍乘公式」的错误说法（实际有
  `Complex.Gamma_mul_Gamma_add_half`），并把 (2.12) 恒等式标记为已完成（`KNc_eq_212`）；
  Thm 3.2 缺口行更新为「模型层已推进、混合围道/三 Beta 项/第三项障碍仍未完成」。

独立数学评估代理仍在运行（尝试补全第三 Beta 项），其结论将并入 `docs/archive/`。

## Round 167（目标 1-6 第 12 轮：K 块数学评估结论——定理 3.2 证明无效、很可能为假）

独立数学评估（读 Li–Liu 原文与论文、推导 + 数值核验）完成，报告写入
`docs/archive/K-block-Thm32-analysis.md`，并汇总进 `docs/K-BLOCK-STATUS.md` §六：

1. 论文证明在 `Re w≤1/4` 的围道上使用了只在 `Re w>1` 收敛的 `S_N` Dirichlet 级数（致命）；
2. `N²/2` 阈值是 `kN` 因子笔误（第三 Beta 项两尺度和为 `kN`，正确计数是 `e^Ξ≤N/2`）；
3. 第三 Beta 项无法通过分步恒等式消去（两个尺度可同时 `<e^Ξ`）；
4. 正确 Euler 乘积/eta 延拓的有效尺度 `Nnm/2^{j+1}` 无下界、趋于 0，尺度截断机制不存在；
5. `N=3000` 数值直接评估连续核显示 `<K_N h,h>` 非零（−0.97…−55.4，远小于 `N²/2`），
   dt 未完全收敛故未认证，但非零结论稳健；该结果同时波及推论 3.3。

**结论**：任务 4（K 块）不能以形式化完成；论文定理 3.2 / 推论 3.3 需要数学修正或撤回。
最终装配保持 `hKvan` 显式假设；He 保留的独立结果是定理 3.1（`P=D`）。

## Round 168（目标 1-6 第 13 轮：K 块非可和性引理 + 论文勘误建议）

- `KModelVacuity` 增加 **`not_summable_SN_of_re_le_one`**：`Re w ≤ 1` 时定义 `SN` 的密度
  级数不可和（由 `singularSeries ≥ 2C₂` 与 p-级数比较），`SN_eq_zero_of_re_le_one` 改为其推论；
  这为「论文在围道上误用 Dirichlet 级数」的批评提供了 Lean 侧的机器核查事实。
- 新增 `docs/paper/K-block-erratum.md`：给论文作者的勘误建议（Thm 3.2 证明无效、
  `N²/2` 阈值笔误、Remark 3.5 sharpness 撤回、Cor 3.3 受影响、Thm 3.1 独立保留），
  并指向 `docs/archive/K-block-Thm32-analysis.md` 的 eta-尺度反例路线。
- `docs/K-BLOCK-STATUS.md` 增补 §七 与新的 Lean 引理条目。

阻塞条件（定理 3.2 数学上未证明/很可能为假）持续第 2 个目标轮次；下一轮如无新数学输入将按政策标记 blocked。

## Round 169（Route A：eta-尺度可复现数值检查；旧非零数值撤回）

- 新增 `scripts/kblock_eta_check.py`（纯 Python+numpy，约 70 秒；`--validate/--main/--all`）：
  实现 `docs/archive/K-block-Thm32-analysis.md` §4.3 的 eta-尺度一维展开，含 C∞ flat-top `ĥ`、
  `L_x`、`I₁/I₃` 高斯-勒让德、正确的 `P_N` Dirichlet 系数、`j/n/m` 截断与误差估计；
  并逐项对照直接 2D 求积做验证（单尺度恒等式 B1,B2↔I₁、B3↔I₃ 优于 1%）。
- 结果（N=3000，e^W=2.72, 7.39, 54.6）：`⟨K_N h,h⟩ = −3.7e−5, −1.3e−4, −2.8e−3`，
  误差 1e−4…1e−2，全部与零一致；W=1 的 j-截断扫描 24→28 幅度从 −8.6e−5 收缩到 −1.5e−5。
- **结论：先前 Round 167 的直接 Toeplitz 求积非零值是 dt-混叠伪影，已撤回**；
  定理 3.2 **未被证伪**，数值反而倾向其成立，但无法认证精确为零。
  仍然成立的否定结论只有关于论文证明的：围道外使用 Dirichlet 级数、`N²/2` 是 `kN` 因子笔误、
  eta-尺度展开无下界；定理本身仍需新的数学证明或更严格的数值/严格重求和。
- 同步修订 `docs/K-BLOCK-STATUS.md` §六/§八、`docs/paper/K-block-erratum.md`、
  `docs/archive/K-block-Thm32-analysis.md`（§4.2 标注撤回、§5 第 5 条修订）、`docs/LEMMA34-STATUS.md` §D.14。

## Round 170（目标：证明或否定定理 3.2——N²/2 版本被显式反例否定）

两条数学路线并行，结果如下：

- `kblock-special-tests` 给出**显式反例**：Li–Liu 的 Riesz 向量 `v_N`（Prop. 7.4）的 t-频率
  支撑为 `[−log(2N/3),−log(N/3)]`（`e^Ξ=2N/3<N²/2`，满足论文 Thm 3.2 假设），但其 K 块
  二次型 `⟨K_N v_N,v_N⟩_model = I_N(Φ) = −c_φ𝔖(N) ≠ 0`（Li–Liu Lemma 7.2 + Thm 7.1，K 侧
  不需要 GRH）；直接用 (2.12) 的四线求积对 N=3000,10000,30000 确认，与 `c_φ𝔖(N)` 相符到
  2e−5…5e−5。四个线对贡献同号同量级，无灾难性相消。
  产物：`docs/archive/K-block-special-tests.md`、`scripts/kblock_special_tests.py`。
- 结论：**Theorem 3.2 的 `N²/2` 版本为假，必须撤回**（连同摘要相应句子与 Remark 3.5 的
  sharpness，且 Remark 3.5 与 Thm 3.2 本身矛盾）。任何成立阈值至多 `log(2N/3)`；
  `e^Ξ<N/2` 版本仍开放。论文的证明错误（Dirichlet 级数越界、kN 因子笔误、第三 Beta 项）
  与 Li–Liu Lemma 7.2 的正确机制（`φ` 的 u-支撑导致 `H₀(k)=0`，不是 t-频率带限）已一并
  写入勘误 `docs/paper/K-block-erratum.md`。
- 早先 `scripts/kblock_eta_check.py` 的 "与零一致" 数值被正式降级为**非证据**：eta-尺度
  重排是条件收敛的，逐项积分未证明；`docs/K-BLOCK-STATUS.md` §八/§九已更正。
- 《K-BLOCK-STATUS》§五/§六/§七/§九、《archive/K-block-Thm32-analysis.md》§8、
  `LEMMA34-STATUS.md` §D.14、`paper/K-block-erratum.md` 已同步。

另一条线（`kblock-tail-rigorous`，eta-尺度严格 j-尾控制）仍在收尾；其结论将用于
`e^Ξ<N/2` 开放问题的后续分析。

## Round 171（eta-尺度严格化 + 阈值扫描；N²/2 反例与 N/2 数值支持）

- `kblock-tail-rigorous` 完成（`docs/archive/K-block-tail-rigorous.md`、`scripts/kblock_tail_rigorous.py`）：
  (S1) eta-核恒等式逐点成立；(S2) 朴素逐项积分不成立（无绝对可积优函数）；
  **(S3) 经 Abel 正则化后二次型恒等式严格成立**，并给出显式 j-尾界。
- 发现并修正 `scripts/kblock_eta_check.py` 的 `c_l` 系数 bug：对 `p>2,p∤N` 正确局部因子为
  `c_{p^v}=1+1/(p−2)`（所有 `v≥1`）；修正后 Dirichlet 检验相对误差 1.2e−11。
- 修正后的严格上界（N=3000，N/2 以下）：W=1,2,4 分别 `|⟨K_N h,h⟩| ≤ 1.15e−6, 8.17e−6, 9.23e−5`，
  区间均含零；部分和比值 ~0.52，仿射外推 ~1e−14。带边扫描在 `e^W≈2000`（>N/2）出现
  `K≈−0.025, −0.54, −2.10`，与 Round 170 的 `v_N` 反例一致。
- 结论：`N²/2` 版本已被反例否定；`N/2` 版本数值上成立（严格上界 + 超零趋势）但仍未证明。
  文档已同步：`docs/K-BLOCK-STATUS.md` §八/§九、`docs/paper/K-block-erratum.md`、
  `docs/archive/K-block-special-tests.md` §9 更正、`docs/LEMMA34-STATUS.md` §D.14。

## Round 172（阈值数值定位 + N/2 以上非零的严格数值认证）

用修正后的 eta-尺度框架（`scripts/kblock_tail_rigorous.py`）对 N=3000 的 flat-top 带限剖面做
阈值扫描并加严格 Abel 尾界：

- `e^W ≤ 1480 < N/2`：部分和几何衰减，严格区间含零（数值支持消失，未证明）；
- `e^W = 1998.2 ≈ 1.33·(N/2)`：`K^(22)=−2.48e−2`，严格尾界给出区间
  `[−3.72e−2,−1.25e−2]`，**不含零 → 机器认证“N/2 以上 K 块非零”**；
- `e^W = 8103`：K≈−2.10；与 Round 170 的 `v_N` 反例（`e^Ξ=2N/3`）一致。
- 结论：数值 onset 在 N/2 附近（flat-top 平滑使其约 1.1–1.3·N/2）；`N/2` 作为精确阈值
  仍开放。

另：新增 `docs/paper/K-block-main-tex-patch.md`——给作者的 `main.tex` 逐段修改草案
（摘要、Theorem 3.2 → 开放问题 remark、Remark 3.5 重写、Corollary 3.3 加条件），尚未改动正文。

## Round 173（N/2 版本的候选证明 + 独立核验启动）

- `kblock-n2-attack` 交付 `docs/archive/K-block-N2-attack.md` 与
  `scripts/kblock_n2_closed_form.py`：声称证明精确闭式
  `⟨K_N h,h⟩ = Σ_{k≥1}𝔖(kN)F(kN)`（`F=2I_1−I_3`，`supp F⊂[0,2e^Ξ]`，`∫F=0`），
  从而 `e^Ξ≤N/2 ⇒ K=0`，阈值 sharp at N/2；`v_N` 精确给出 `F(N)=−c_φ`，闭式复现
  `−c_φ𝔖(N)`。数值：闭式在 e^W≤N/2 为 0，e^W=1998.2 给 −2.5474e−2（落在 Round 172
  严格区间内），e^W=8103 给 −2.1007（与 eta 部分和一致），`∫F=−6.7e−15`。
- 已派 `kblock-referee` 做独立 adversarial 核验（eta Abel 修复、ηP_N 全纯/增长、跨
  `Re w=1` 水平边、端点光滑性、sharpness、L² 连续性）；在报告出来前 N/2 仍标为“待核验”。
- 修复 `scripts/kblock_tail_rigorous.py` 的 I3 求积 bug（θ 曾取 [0,π]，应为 [0,π/2]）；
  其主结果使用 F_fft，不受影响；修复后 Ffun 与 F_fft 相符 5e−9。
- 文档已加 provisional 记录：`docs/K-BLOCK-STATUS.md` §十一、`docs/paper/K-block-erratum.md` §四。

## Round 174（referee 核验：N/2 结论数学上正确，证明需 4 项修复）

`kblock-referee` 完成独立 adversarial 核验（`docs/archive/K-block-referee-report.md`，497 行）：

- **T1（闭式）原陈述对复 `ĥ` 为假**（`F` 把 `conj(ĥ)` 用于两个因子上，`ĥ→iĥ` 使 `F→−F`），
  需改为半双线性 `F_h`；对实 `ĥ` 则成立。
- **Lemma A**：MINOR GAP——ε-Abel 因子/围道控制正确，但 `Σ|c_l^ε|l^{−σ}≤η_εP_N` 不成立、
  j-级数控制收敛缺可和优函数；可用 tail note 的一致 Abel 界修复。
- **Lemma B/C/D**：PROVED（B 仅需改“F̃ 整函数”的措辞——`F(0)≠0` 使 `w=0` 有极点，但 `c>1`
  线不经过；C 中 `ηP_N` 在 `Re w>0` 全纯、`F̃` 在 `Re w≥c₀>0` 快速衰减、`w=1` 留数由 `F̃(1)=0`
  消去；D 的 `∫F=0` 正确）。
- **Corollary 1**（给定 T1）PROVED；**Theorem 2 sharpness** 为 SERIOUS GAP（原文仅数值）：
  referee 给出严格路线（`N/2<e^Ξ<N` 下带边集中；`e^Ξ≥2N/3` 用 `v_N`）。
- **Prop. 5.1/v_N** PROVED；**C1（N/2 阈值）数学上为真**，但证明需上述修复；未发现 N/2 反例。
- 另确认：`scripts/kblock_tail_rigorous.py` 的 I3 已无 bug（θ 已为 [0,π/2]；Ffun 与 F_fft 5e−9），
  tail note 的 `F(2.5)` 是文档笔误（真值 −7.463112）；主结果使用的 F_fft 不受影响。

已把修复任务发回 `kblock-n2-attack`：半双线性 `F_h`、Lemma A 一致 Abel 界、sharpness 严格证明、
`C_c^∞→H²` 延拓，产出 `docs/archive/K-block-N2-attack-v2.md`。

## Round 175（v2 修复完成，等待 referee 最终复核）

`kblock-n2-attack` 交付 `docs/archive/K-block-N2-attack-v2.md`（670 行）与更新脚本，
按 referee 6 项要求修复：R1 半双线性 `F_h`（复 `ĥ` 的 bug）；R2 Lemma A 的一致 Abel 界/
正卷积界与控制收敛；R3 `F_h` 光滑性/支撑、`F̃_h` 在 `Re w>0` 的衰减、η/P_N 增长；
R4 sharpness 严格证明（下带边集中 + `v_N` 覆盖）；R5 `H²` 延拓；R6 文档笔误。
结论不变：N/2 定理（含复 `ĥ` 与带限 `H²` 类）、sharpness、`v_N` 精确值。

数值检查已更新：复 `ĥ` 相位不变（v1 双线性表达式旋转）；下带边 sharpness 数值趋近
证明的极限 −0.16029；`∫F_h=0`；闭式与 eta 部分和/v_N 一致。

已把 v2 交回 `kblock-referee` 做最终 bounded 复核（只查 6 项修复与 §5/§6）；通过后
即可把 N/2 记为已证，并更新论文修正草案/验收文档。

## Round 176（referee 最终复核通过：N/2 定理为完整证明；论文修正终稿）

`kblock-referee` 二轮复核结论（addendum 写入 `docs/archive/K-block-referee-report.md`）：

- R1 半双线性 `F_h`、R2 Lemma A 一致 Abel 界/控制收敛、R3 `F̃_h` 极点/衰减、
  R4 sharpness（两情形严格证明）、R5 `H²` 延拓：**全部 REPAIRED**；
- Prop. 7.1 与数值 [D]–[G] 一致；
- 总体：v2 是 **T1（精确闭式）、C1（`e^Ξ≤N/2 ⇒ K=0`）、S1（sharpness）的完整证明**，
  模 tail note 的初等求和界 `B(L)≤C₁log(eL)` 与标准分析；Lemma A 已在 v2 内重证；
- 剩余仅为文档级修正（floor 等式显示、§8.1 的 1e−7 措辞、Appendix B 中间常数、脚本引用），
  已要求 v2 作者修正。

因此 **K 块数学问题已解决**：K 在 `e^Ξ≤N/2` 消失且阈值 sharp，`N²/2` 为假。
论文修正终稿已写：`docs/paper/K-block-erratum.md`（最终结论/修改清单）与
`docs/paper/K-block-main-tex-patch.md`（可直接套用的摘要/Theorem 3.2/Remark 3.5/Cor 3.3/
附录骨架 LaTeX 片段，正文尚未改动）。

Lean 侧：`hKvan` 的数学内容已解决，但把新证明形式化（eta-尺度恒等式 + Mellin 反演 +
围道平移 + `F_h` 性质）是新的分析工程；在完成前 Lean 仍为条件版，不能宣称无条件推论 3.3。

## Round 177（main.tex 应用 K 块 N/2 修正并编译通过；下游定理清查）

**论文修改（用户确认“就这样写”）**：

- 摘要：删 “weaker threshold N²/2” 句，改为 P–D 与 K 项同一 sharp 阈值 `e^Ξ≤N/2`；
- Theorem 3.2：阈值改为 `e^Ξ≤N/2`，证明替换为 4 步 sketch（F_h、Mellin 表示、w-围道平移与
  ζ 极点由 `∫F_h=0` 消去、`Re w>1` 展开得 `Σ𝔖(kN)F_h(kN)`、支撑给消失）；
- Remark 3.5：sharpness 改在 N/2；`ν_N` 窗口整体在 `log(N/2)` 之上（非 straddle），其 K 值
  `−c_φ𝔖(N)≠0` 是 sharpness 见证；
- Corollary 3.3：加证明（Thm 3.1 + Thm 3.2），成为无条件推论；
- 新增 Appendix `app:K`：完整证明（`F_h` 性质、eta-尺度恒等式与 Abel 正则化、Mellin 反演、
  围道平移与留数 `F_h(1)=0`、闭式、sharpness 两情形、`v_N`、`H²` 延拓）；
- `tectonic` 编译成功（`docs/paper/main.pdf`），无 undefined reference；仅有原有排版警告。

**下游定理清查**：§4 HS 归约、§4 Poisson 局部性、§5 变分上确界、§6 矩阵元恒等式、§7 认证反例、
§8 数值判定、§9 结构讨论均不依赖 K 块阈值；`thm:quant`（`e^Ξ<N²/2` 的 P−D 定量界）与 K 无关，
保持原样；正文 `N^{2}/2` 仅剩该处。之前依赖 `N/2<e^Ξ<N²/2` 上 K=0 的表述仅存在于旧草稿/archive，
已加更正说明或删除。

**文档同步**：`docs/paper/投稿说明.md`（Thm 3.2 改“已证”+ 2.3 节）、`docs/LEMMA34-STATUS.md`
（§D.15）、`docs/REMAINING.md`、`docs/SUMMARY.md`、`lean/HANDOFF.md` §15、`docs/K-BLOCK-STATUS.md`
§十二、`docs/paper/K-block-main-tex-patch.md` 标记已应用、archive/`S轮深挖`/`numerical-verdict`
加更正说明。

**Lean 状态不变**：`hIntK`、`hKvan` 仍为 `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的
显式假设；K 块新证明未形式化。下一步若要 Lean 无条件版，需要形式化 eta-尺度恒等式、Mellin 反演、
围道平移与 `F_h` 性质。

## Round 206（ContourFinal 的 P/D 装配收口）

新增 `ContourFinal.T_N_quadForm_vanishes_on_band_PDI`（已构建、审计通过）：

- 旧版 `T_N_quadForm_vanishes_on_band` 保留五个假设（hIntP/hIntD/hIntK/hPident/hKvan）以兼容旧调用；
- 新版把 P/D 可积性与 P 块 Fubini 识别替换为已有定理：
  `kernelIntegrable_Pkernel_forall`、`kernelIntegrable_DkernelC_forall`、
  `TquadFormKernel_Pkernel_eq_PquadForm_of_band`；
- 新版签名只剩 `hIntK` 与 `hKvan` 两个显式输入。

这是纯装配，不新增数学假设；Theorem 3.2 的 K 块分析证明仍未形式化。
审计：AUDIT PASSED，1003 reports / 1000 declarations，0 unexpected axioms。

## Round 207（历史记录，当时仅完成 hIntK 的一致界）

新增 `lean/paper/src/ContourIntegrableK.lean`：

- `norm_Kminus_uniform_two` / `norm_KminusG_uniform_two`：不同竖线上 `K_-`/`K_-^G` 的一致界；
- `norm_SNc_analytic_line_le`：`SNc` 沿竖线的线性增长；
- `norm_KkernelC_uniform`：`‖KkernelC N (onLine α t) (onLine β u)‖ ≤ C`，
  对 `0<α,β<1/2`、`α+β<1` 与所有 t,u 一致。

**未完成**：`KernelIntegrable (fun s z => KkernelC N s z)`。剩余障碍是
`KkernelC` 沿竖线的 `AEStronglyMeasurable`；Mathlib 当前没有 Gamma/zeta 的全局
可测性引理，直接 `measurability` 失败。下一步可改走 Beta 区域（用 `measurable_beta_both`
和 `KminusG_eq_Kminus`）或先补 Gamma/zeta 可测性。

以上为 Round 207 时的状态。此后的六项可积性证明已合入 `main`。

## 解析延拓 K 核的可积性

- `continuous_KkernelC_onLines` 在开 Beta 区域逐点证明 Gamma 商、zeta 和 Euler 乘积的联合连续性。
- `kernelIntegrable_KkernelC` 复用 Round 207 的一致界并证明内层积分的可测性，完成六个可积性分量。
- `ContourFinal.T_Nc_quadForm_vanishes_on_band` 使用解析延拓 `KNc` 装配 P/D/K 三块，
  K 块的剩余输入是 `hKvan`。旧版 Dirichlet 级数模型的接口继续供已有调用使用。

## 两条独立竖线上的第 3 节定性结论

`ContourKernelHS` 证明剩余核在四对竖线上均为 Hilbert–Schmidt。`PDFourierBand` 用单位 L² 傅里叶变换定义每条线的频带，并分别逼近两条线的数据。`KIndependentLines` 先证明两个光滑剖面的加权线积分可以用同一个剖面表示，再由连续性得到 `ContourFourierCollapse` 中的两条完整消失定理。K 和剩余核的结论取两条不同竖线，实部都在 (0, 1/2)。P/D 的对角公式允许任意两条正竖线。


## 第 6 节的双窗口矩阵元

`lean/paper/src/RieszWindowShifts.lean` 中的 `riesz_matrix_eq_lambdaSum_sub_modelSum` 以两条竖线上的实际 Riesz 窗口为输入，左端为解析延拓剩余算子的混合积分。对两个实光滑紧支窗口，若支撑满足 $0<a_f\le b_f<a_g\le b_g$，右端为 `lambdaSum` 减 `modelSum`。算术项含 $1/N$，模型项使用 `Jfun`。正移位上界为 $\lceil b_g-a_f\rceil-1$，负移位及模型上界为 $\lceil b_f+b_g\rceil-1$。本定理取 $N>2$ 和两条位于 $(0,1/2)$ 的不同竖线。

`RieszWindowForm.lean` 先还原单窗口的二次型，`RieszWindowMatrix.lean` 以复极化分离两个窗口并证明模型项的截断，`RieszWindowShifts.lean` 再逐项重排正负同余类。窗口在闭支撑区间的两个端点取零，所以在整数端点上也得到严格截断。原文“exactly”若指每个允许的移位必有非零贡献，则零窗口即给出反例。


## 第 7 节的三个具体阈值与 Hexagon 单移位

`deltaN_90014_enclosure`、`deltaN_90026_enclosure` 和 `deltaN_40022_enclosure` 给出脚本复算表中的双边阈值。证明只用固定的 Mathlib 和仓库定义。对数用有限有理级数核验，孪生素数常数使用 $\zeta(2)$ 的 Euler 乘积和显式的 $1-P^{-2}$ 尾界。各固定窗口的独立整数区间与 Lean 证书见[剩余路线图](REMAINING.md)。插值窗口已有逐单元能量公式和精确模型积分，见 `CertificateWindowMesh.lean` 与 `CertificateCellMoments.lean`。

`hexagon_matrix_eq_neg_bias` 证明论文附录的矩阵元恒等式 $-B_N/N$，`hexagon_bias_le_hardy_norm` 将其接到 Hardy 压缩的算子范数。后续的 `hexagon_prime_pairs_and_original_norm` 给出了每个充分大区间的模数个数下界。


`HexagonEnergy.lean` 中的 `hexagon_bias_norm_estimate` 对 $\alpha=1/\log N<\beta<1/2$、$0<H\le M<N/20$ 给出
$$
|B_N(B)|\le C(g)\, M\sqrt{N/H}\,\|T_N\|.
$$
下窗口 $B$ 支撑在 $[M,2M]$ 中长至多 $H$ 的区间上，满足 $|B|\le1$、$|B'|\le1/H$。常数只依赖固定的上窗口 $g$，由 `hexagonUpperEnergy` 给出。该归一化只给出窗口范数的上界，零窗口也满足这些条件。后续的 `hexagon_normalized_positive_row` 构造符合这些条件的正偏差窗口。


## 第 7 节固定窗口与独立整数检查

`witness40022_quotient_le`、`witness90014_quotient_le`、`witness90026_quotient_le` 分别将归档中的具体插值窗口接到纸面指定竖线上的 Hardy 压缩。`n0/check_window_intervals.py` 从同一批精确二进制系数独立计算三个窗口的 $Q$，三个区间都落在原脚本的报告区间内。最小的 $Q-\delta_N$ 下界在 $N=40022$，为 0.000652411529。各区间、复现命令及尚待 Lean 内核复核的数值步骤见 [剩余路线图](REMAINING.md#第-7-节三个固定窗口的整数复核)。

Lean 还逐项核验了三份窗口在 $m=3$ 的完整算术贡献，覆盖两个方向各 250、60、60 个移位，合计 740 项。见 `SectionSevenTests.lean` 中的三条 `*_arithmetic_row_three` 定理。
