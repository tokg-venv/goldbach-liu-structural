# K 块相关论文陈述的勘误建议（Theorem 3.2 / Corollary 3.3 / Remark 3.5）

> 2026-12-05。本文件供论文作者修正 `docs/paper/main.tex` 使用。依据：
> `docs/archive/K-block-Thm32-analysis.md`、`docs/K-BLOCK-STATUS.md` §六、
> Lean 形式化 `KModelContinuation`（Prop 4.4 已证）与 `KModelVacuity`（当前定义的围道空洞性已证）。

## 一、需要修正的陈述

1. **Theorem 3.2（K_N 消失，`thm:K`，main.tex 256-277）** 的证明无效（注意：定理本身未被证伪；见第 5 条的修订）：
   证明第一行把 `S_N(w)=Σ_k 𝔖(kN)k^{-w}` 用在围道 `Γ_N×Γ_N` 上，但该 Dirichlet 级数只在
   `Re w>1` 收敛（Li–Liu (2.10)/Lemma 4.3），围道上 `Re w = Re(s+āz) ∈ (0,1/4]`。
   围道上的模型是 (2.12) 的亚纯延拓，不是三 Beta 项之和。
2. **`N²/2` 阈值是因子 `kN` 的笔误**：第三 Beta 项两个尺度为 `x` 与 `kN−x`（和为 `kN`），
   正确形式计数给出 `e^Ξ ≤ N/2`；摘要（main.tex 60-61）与 Remark 3.5（283-295）的
   "两阈值都 sharp" 表述缺乏依据。注意：正确形式计数本身也不构成证明（见第 4 条）。
3. **第三 Beta 项是本质障碍**：两尺度在 `kN<2e^Ξ` 时可同时 `<e^Ξ`，无表示可避免。
4. **正确的 Euler 乘积/eta 延拓没有尺度下界**：有效尺度 `A=Nnm/2^{j+1}` 随 `j→∞` 趋于 0；
   论文"每项支撑在 `kN∈[N,N²]`"的机制不存在。
5. **数值检查（修订）**：早期直接 Toeplitz 求积给出的 O(1) 非零值（约 −0.97 … −55.4）已被撤回——它们来自未收敛的 dt-混叠。可复现的 eta-尺度一维计算（`scripts/kblock_eta_check.py`，N=3000，e^W=2.72–54.6）给出与零一致的值（−3.7e−5 … −2.8e−3，误差 1e−4…1e−2），且幅度随 j-截断增大而收缩。**因此没有反例认证；定理 3.2 的"真/假"仍未知。**

## 二、受影响的推论

- **Corollary 3.3（`cor:T`）** 依赖 `K_N` 在带限类上为零；若 Theorem 3.2 不成立，
  推论 3.3 不能声称。注意：我们的 Lean 装配已证 `T_N = P + D + K` 且 `P+D` 精确相消
  （`ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的 `hKvan` 输入之外部分），故 K 的
  非零会使 `T_N` 非零；数值结果同样波及推论 3.3。
- **Remark 3.5（sharpness）** 需撤回或重算。
- **Theorem 3.1（P=D）** 不受影响，仍独立成立。

## 三、建议的处理方式

1. 在论文中把 Theorem 3.2 与 Corollary 3.3 标注为"待确认/证明有缺口"，或暂时撤回；
2. 用 eta-尺度显式和（`docs/archive/K-block-Thm32-analysis.md` §4.3/§7）做一维严格重求和或更大 j 的误差控制计算——目前数值与零一致，既未证明也未证伪；
3. 若 Theorem 3.2 最终被证伪，则需要检查依赖它的 Goldbach 条件结论是否仍可通过其他途径得到；若被证明，则按本仓库条件版路线补证明；
4. 本仓库的 Lean 形式化保持条件版：`hKvan` 是显式假设，最终定理
   `ContourFinal.T_N_quadForm_vanishes_on_band_PDI` 的命名与文档已注明不能宣称无条件推论 3.3。