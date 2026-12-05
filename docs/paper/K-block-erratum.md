# K 块相关论文陈述的勘误建议（Theorem 3.2 / Corollary 3.3 / Remark 3.5）

> 2026-12-05。本文件供论文作者修正 `docs/paper/main.tex` 使用。依据：
> `docs/archive/K-block-Thm32-analysis.md`、`docs/K-BLOCK-STATUS.md` §六、
> Lean 形式化 `KModelContinuation`（Prop 4.4 已证）与 `KModelVacuity`（当前定义的围道空洞性已证）。

## 一、需要修正的陈述

1. **Theorem 3.2（K_N 消失，`thm:K`，main.tex 256-277）** 的证明无效：
   证明第一行把 `S_N(w)=Σ_k 𝔖(kN)k^{-w}` 用在围道 `Γ_N×Γ_N` 上，但该 Dirichlet 级数只在
   `Re w>1` 收敛（Li–Liu (2.10)/Lemma 4.3），围道上 `Re w = Re(s+āz) ∈ (0,1/4]`。
   围道上的模型是 (2.12) 的亚纯延拓，不是三 Beta 项之和。
2. **`N²/2` 阈值是因子 `kN` 的笔误**：第三 Beta 项两个尺度为 `x` 与 `kN−x`（和为 `kN`），
   正确形式计数给出 `e^Ξ ≤ N/2`；摘要（main.tex 60-61）与 Remark 3.5（283-295）的
   "两阈值都 sharp" 表述缺乏依据。
3. **第三 Beta 项是本质障碍**：两尺度在 `kN<2e^Ξ` 时可同时 `<e^Ξ`，无表示可避免。
4. **正确的 Euler 乘积/eta 延拓没有尺度下界**：有效尺度 `A=Nnm/2^{j+1}` 随 `j→∞` 趋于 0；
   论文"每项支撑在 `kN∈[N,N²]`"的机制不存在。
5. **数值证据（未认证）**：`N=3000` 时 `<K_N h,h>` 在支撑边 2.7–2697（≪N²/2）非零
   （约 −0.97 … −55.4）；dt 未完全收敛，故这是强证据而非反例认证，但非零的定性结论稳健。

## 二、受影响的推论

- **Corollary 3.3（`cor:T`）** 依赖 `K_N` 在带限类上为零；若 Theorem 3.2 不成立，
  推论 3.3 不能声称。注意：我们的 Lean 装配已证 `T_N = P + D + K` 且 `P+D` 精确相消
  （`ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的 `hKvan` 输入之外部分），故 K 的
  非零会使 `T_N` 非零；数值结果同样波及推论 3.3。
- **Remark 3.5（sharpness）** 需撤回或重算。
- **Theorem 3.1（P=D）** 不受影响，仍独立成立。

## 三、建议的处理方式

1. 在论文中把 Theorem 3.2 与 Corollary 3.3 标注为"待确认/证明有缺口"，或暂时撤回；
2. 用 eta-尺度显式和（`docs/archive/K-block-Thm32-analysis.md` §4.3）做一维数值/严格反例；
3. 若 Theorem 3.2 确为假，则需要检查依赖它的 Goldbach 条件结论是否仍可通过其他途径得到；
4. 本仓库的 Lean 形式化保持条件版：`hKvan` 是显式假设，最终定理
   `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的命名与文档已注明不能宣称无条件推论 3.3。
