# K 块相关论文陈述的勘误建议（Theorem 3.2 / Corollary 3.3 / Remark 3.5）

> 2026-12-05，Round 170 更新。本文件供论文作者修正 `docs/paper/main.tex` 使用。依据：
> `docs/archive/K-block-special-tests.md`（反例推导与数值）、
> `docs/archive/K-block-Thm32-analysis.md`（证明缺口分析）、`docs/K-BLOCK-STATUS.md` §六/§九，
> Lean 侧 `KModelContinuation`（Prop 4.4 已证）与 `KModelVacuity`（当前定义的围道空洞性已证）。

## 一、需要修正的陈述

1. **Theorem 3.2（K_N 消失，`thm:K`，main.tex 256–277）在 `N²/2` 阈值下为假，必须撤回。**
   显式反例：Li–Liu 的 Riesz 向量 `v_N`（Li–Liu Prop. 7.4）满足
   `supp_t v_N ⊂ [−log(2N/3), −log(N/3)]`，即 `Ξ = log(2N/3)`，`e^Ξ = 2N/3 < N²/2`（`N>4/3`），
   满足 Theorem 3.2 的全部假设；但其 K 块二次型
   `⟨K_N v_N,v_N⟩_model = I_N(Φ) = −c_φ𝔖(N) ≠ 0`（Li–Liu Lemma 7.2 + Theorem 7.1；K 侧不需要 GRH）。
   直接从 (2.12) 的四线求积独立确认：N=3000,10000,30000 时与 `c_φ𝔖(N)` 相符到 2e−5…5e−5。
   推导与数值见 `docs/archive/K-block-special-tests.md`，脚本 `scripts/kblock_special_tests.py`。
2. **摘要中的 "weaker threshold `e^Ξ<N²/2`" 句必须撤回。** 任何成立的阈值至多为 `log(2N/3)`。
3. **Remark 3.5 的 sharpness 表述必须撤回，且它与 Theorem 3.2 自身不一致**：
   按论文给出的 `ν_N` 频率窗口（半径约 `log N+0.405`，`e^Ξ≈1.5N`），`ν_N` 恰好落在
   Theorem 3.2 声称的 `N²/2` 范围之内——即论文的 sharpness 例子本身就是反例。
4. **论文的证明还有独立的错误**（即使不看反例也应修正）：
   (a) 在围道 `Re w≤1/4` 处使用了只在 `Re w>1` 收敛的 `S_N` Dirichlet 级数；
   (b) `N²/2` 阈值是 `kN` 因子笔误（第三 Beta 项两个尺度为 `x` 与 `kN−x`，和为 `kN`，
   正确形式计数至多给 `e^Ξ≤N/2`）；
   (c) 第三 Beta 项无法按论文机制消去；
   (d) 正确的 Euler 乘积/eta 延拓没有尺度下界（`A=Nnm/2^{j+1}` 趋于 0）。
   因此本定理需要**新的陈述与新的证明**，不是补几行估计的问题。
5. **数值证据的更正**：`scripts/kblock_eta_check.py` 早期版本对 `p>2,p∤N` 的 `c_l` 局部因子
   写错（应为 `1+1/(p−2)` 对每个 `v≥1`），其“与零一致”值因此无效；修正后（`scripts/kblock_tail_rigorous.py`）
   eta-尺度展开经 Abel 正则化是严格的，并给出显式 j-尾界：N=3000 时 `e^Ξ≤54.6` 下
   `|⟨K_N h,h⟩| ≤ 1.2e−6 … 9.2e−5`（区间含零，支持但未证明 `N/2` 版本）。
   **带边反例的可靠数值来自第 1 条**（`v_N`，O(1) 值，与 `c_φ𝔖(N)` 相符到 5e−5）。

## 二、受影响的推论

- **Corollary 3.3（`cor:T`，`T_N` 坍缩）**：它只在 `e^Ξ<N/2` 范围内调用 Theorem 3.2；
  该范围**不被** `v_N` 反例覆盖（`v_N` 有 `e^Ξ=2N/3>N/2`）。所以 Corollary 3.3 的状态不变：
  **仍条件于尚未证明的 `N/2` 版本**，不能声称无条件成立。
- **Theorem 3.1（`P=D`，`e^Ξ<N/2`）**：独立成立，不受影响。
- **Li–Liu 的 Lemma 7.2 / Theorem 7.1 / 条件 Goldbach 结论**：不受影响；他们的 K 项机制
  来自 `φ` 在 u 变量的紧支撑与整数采样 `H₀(k)=0 (k≥2)`，不是带限 t-频率消失。

## 三、建议的处理方式

1. 撤回 Theorem 3.2 的 `N²/2` 版本、摘要相应句子、Remark 3.5 的 sharpness；
2. 若保留 K 块讨论，只保留可证的 `e^Ξ<N/2` 猜想（明确标为 open），并引用 `v_N` 作为
   `N/2<e^Ξ<N²/2` 不可行的反例；
3. 用 `docs/archive/K-block-special-tests.md` 的推导重写 K 块章节（Li–Liu Lemma 7.2 的正确
   机制 + 带限反例），不要再把 "t-频率带限" 当作 Li–Liu 式整数尺度消失的替代；
4. 本仓库的 Lean 形式化保持条件版：`hKvan` 是显式假设，最终定理
   `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的文档已注明不能宣称无条件推论 3.3。
## 四、Round 173 更新：N/2 版本出现候选证明（待独立核验）

`docs/archive/K-block-N2-attack.md` 声称证明了修正后的 K 块定理：对每个带限 `h`，
`⟨K_N h,h⟩ = Σ_{k≥1}𝔖(kN)F(kN)`（`F=2I_1−I_3`，`supp F⊂[0,2e^Ξ]`，`∫F=0`），从而
`e^Ξ≤N/2 ⇒ K=0`，且阈值 N/2 为 sharp；`v_N` 在 `e^Ξ=2N/3` 精确复现 `−c_φ𝔖(N)`。
独立 adversarial referee 已核验（`docs/archive/K-block-referee-report.md`）：**N/2 结论数学上正确**，但原书面证明需修复——复 `ĥ` 需要半双线性 `F_h`（原 `F` 对复 `ĥ` 使 T1 为假）、Lemma A 的 j-级数控制收敛需用一致 Abel 界、sharpness 需严格证明（路线：`N/2<e^Ξ<N` 的下带边集中 + `e^Ξ≥2N/3` 的 `v_N`）、`C_c^∞` 到 `H²` 的延拓需补。修复版（`K-block-N2-attack-v2.md`）正在整理；在它完成前，正文修正仍按“N²/2 撤回、N/2 标为待修复证明”处理。

**若核验通过，本文件第 1 条应改为**：Theorem 3.2 不是撤回，而是把阈值从 `N²/2` 改为 `N/2`
并换用新证明；摘要的“weaker N²/2”句删除，改为“K 项在 `e^Ξ≤N/2` 消失且阈值 sharp”；
Remark 3.5 的 sharpness 改为 N/2；Corollary 3.3 变为无条件（在 Theorem 3.1 之后）。
在 referee 结论出来之前，先按本文件前三条（撤回 N²/2 版本）处理。