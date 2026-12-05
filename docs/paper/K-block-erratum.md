# 论文 K 块相关陈述的最终修正建议（Theorem 3.2 / Corollary 3.3 / Remark 3.5）

> 2026-12-06，最终版（Round 176）。依据：`docs/archive/K-block-N2-attack-v2.md`（完整证明）、
> `docs/archive/K-block-referee-report.md`（两轮独立核验，最终结论：完整证明，仅余文档级修正）、
> `docs/archive/K-block-special-tests.md`（`N²/2` 反例）、`docs/K-BLOCK-STATUS.md` §九–§十一。
> `docs/paper/main.tex` 尚未改动；具体 LaTeX 替换段见 `docs/paper/K-block-main-tex-patch.md`。

## 一、最终数学结论

1. **`N²/2` 版本为假，必须撤回。** 反例：Li–Liu 的 Riesz 向量 `v_N`（Prop. 7.4）的 t-频率支撑
   为 `[−log(2N/3), −log(N/3)]`，`e^Ξ=2N/3<N²/2`，但 `⟨K_N v_N,v_N⟩=−c_φ𝔖(N)≠0`
   （Li–Liu Lemma 7.2 + Theorem 7.1；四线数值确认到 5e−5）。因此摘要的 “weaker threshold
   `N²/2`” 句、Remark 3.5 的 `N²/2` sharpness 表述都必须删除。
2. **正确阈值是 `N/2`，且已证明。** v2 证明：对每个带限 `h`（复 `ĥ∈C_c^∞` 或带限 `H²` 类）
   ```
   ⟨K_N h,h⟩_model = Σ_{k≥1} 𝔖(kN) F_h(kN),
   F_h(A)=2Re I_1^h(A)−I_3^h(A)（半双线性单尺度 q-form），
   F_h 实值、C^∞、supp F_h⊂[0,2e^Ξ]、∫F_h=0；
   ```
   于是 `e^Ξ≤N/2 ⇒ kN≥N≥2e^Ξ ⇒ F_h(kN)=0 ⇒ K=0`；且阈值 sharp（`N/2<e^Ξ<N` 的下带边构造 +
   `e^Ξ≥2N/3` 的 `v_N`）。
3. **证明的外部输入**：tail note 的初等求和界 `B(L)≤C₁log(eL)` 与标准分析（Abel 定理、
   Beta/分步恒等式、ζ 凸性界）；Lemma A（eta-尺度恒等式）已在 v2 内重新证明。
4. **独立核验**：两轮 adversarial referee 均确认数学结论；第二轮逐项判定 R1–R5 全部
   REPAIRED，只剩文档笔误（已要求 v2 作者修正）。

## 二、论文必须做的修改

1. **摘要**：删除 “The vanishing of the K-term holds under the weaker threshold `e^Ξ<N²/2`,
   and both thresholds are sharp.”，改为
   > “The P–D cancellation and the vanishing of the K-term hold under the same sharp threshold
   > `e^Ξ≤N/2`; consequently `T_N` vanishes on the band-limited class `e^Ξ<N/2`.”
   第一句 “on test functions whose t-frequency support lies below `log(N/2)` …” 本身正确，保留。
2. **Theorem 3.2**：阈值改为 `e^Ξ≤N/2`；证明替换为新证明（正文 4 步 sketch + 附录完整证明，
   见第三节）。**不得**再出现 `N²/2`。
3. **Remark 3.5**：重写 sharpness：
   - `N²/2` sharpness 表述删除；
   - `ν_N` 的频率窗口为半径约 `log N+0.405`（即 `e^Ξ≈1.5N`），它**整体位于 `log(N/2)` 之上**，
     不是 “straddles `log(N/2)`”；它落在带外，故 Corollary 3.3 不覆盖它；
   - 其 K 值 `−c_φ𝔖(N)≠0` 是 sharpness 的见证（说明阈值不能到 `log(1.5N)`），最终 sharpness
     在 `N/2`（由 `N/2<e^Ξ<N` 的下带边构造证明）。
4. **Corollary 3.3**：保留原陈述（`e^Ξ<N/2` 时 `⟨T_N h,h⟩=0`），但它在新的 Theorem 3.1 +
   Theorem 3.2（N/2）之后**不再需要额外假设**，应写成无条件推论。
5. **Theorem `thm:quant`（P−D 定量界，`e^Ξ<N²/2`）**：与 K 块无关，保持原样；建议在文字中
   明确它只涉及 `P_N−D_N`，不要与 K 消失混在一起。
6. **任何在 `N/2<e^Ξ<N²/2` 使用 K=0 的后续语句**：删除或改用精确闭式
   `Σ𝔖(kN)F_h(kN)`（一般非零）。依赖 `e^Ξ<N/2` 的结论不受影响。

## 三、新证明在论文中的组织建议

**正文 Theorem 3.2 的 proof sketch（约 10 行）**：
1. 对 `w=s+āz` 写出 `⟨K_N h,h⟩` 的 Mellin 表示（正则化核，`Re w<1`）；
2. 把 `w`-围道移到 `Re w>1`：`ζ` 在 `w=1` 的极点由 `F̃_h(1)=∫F_h=0` 消去；
3. 在 `Re w>1` 展开 `S_N(w)=Σ_k𝔖(kN)k^{−w}`，逐项 Mellin 反演得 `Σ_k𝔖(kN)F_h(kN)`；
4. 由 `supp F_h⊂[0,2e^Ξ]` 得 `e^Ξ≤N/2 ⇒ F_h(kN)=0`；sharpness 引用附录构造。

**附录（完整证明）**：
1. 单尺度 q-form `F_h` 的定义与性质（第 1 节；复 `ĥ` 必须用半双线性 `F_h`）；
2. eta-尺度恒等式与 Abel 正则化、一致 Abel 求和界（第 2 节）；
3. Mellin 反演、`F_h` 的支撑/光滑性/`∫F_h=0`（第 3 节）；
4. 围道平移与 `ζ` 极点消去、逐项反演（第 3–4 节）；
5. sharpness 两情形（第 6 节）；
6. `C_c^∞` 到带限 `H²(Γ_N)` 的延拓（第 5 节）。

**数值验证**（N=3000 的表、`∫F_h≈0`、`v_N` 数值）：放补充材料/仓库 `docs/`，不作为论文证明内容。

## 四、对论文主线的影响（给作者的判断）

- 主结论（`T_N` 在 `e^Ξ<N/2` 上坍缩）**保留，并从依赖 sketch 升级为定理**：
  因为 P/D 与 K 现在在同一阈值 `N/2` 上都有证明；
- 失去的只是 “K 在更宽 `N²/2` 带内也消失” 这个**假的**额外结论；
- “band-edge operator” 的叙事仍成立（零带到 `log(N/2)≈logN`，band edge 在 `log(N/2)`）；
- 后续定理：依赖 `e^Ξ<N/2` 的不受影响；依赖 `N/2<e^Ξ<N²/2` 上 K=0 的全部失效，需改用
  精确闭式或删除。
