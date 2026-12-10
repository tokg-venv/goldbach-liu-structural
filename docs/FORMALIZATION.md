# Lean 形式化指南

> **2026-12-06 更新**：本文档的规模数字与部分状态表已过时（例如 Lemma 7.2 的
> (7.9)/(7.12) 已在 `H0Seven12Full/H0DecayNine` 完成，当前是 216 文件 / 30,458 行 /
> 999 条声明）。权威逐项清单见
> [docs/formalization/LEAN-COMPLETION-AUDIT.md](formalization/LEAN-COMPLETION-AUDIT.md)。
> 本文档保留为历史说明；冲突时以审计文档为准。

本文件说明 `lean/paper/` 里到底形式化了什么、怎么构建、怎么核验，以及**没有什么**。

## 一、规模（实测）

| 项 | 值 |
|---|---|
| 源文件 | 153 |
| 行数 | 13,066 |
| 定理/引理 | 455 |
| 审计报告 | 457（一个名字在两个模块里各定义一次）|
| 越权公理 | 0 |
| Lean 版本 | 4.35.0 |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

本轮（Rounds 41–90，2026-11-30）新增了 Li–Liu §7 的 Mellin 模型链：
`MellinPow1.lean`–`MellinPow35.lean` 与 `MellinBundle.lean`（共 36 个模块，合计 3,497 行，
73 条定理/引理），其中 (7.8) 的最终定理在 `MellinPow35.lean`（`Htilde0_eq_contourRHS_complete`）
与 `MellinBundle.lean`（一行假设的打包版 `Htilde0_eq_contourRHS_model`）。

声明最多的六个模块：

| 模块 | 声明数 | 内容 |
|---|---|---|
| `CountCoprime.lean` | 45 | 命题 3.5 的 $e^{2s}$ 计数链：配对集、纤维分解、三族计数、精确和、渐近 |
| `Paper.lean` | 18 | 论文陈述层的符号与常数 |
| `Critical.lean` | 15 | 临界曲线 $h_{\mathrm{crit}}(N)$ 与 $(S)$ 的等价强度 |
| `PNFactor.lean` | 12 | $P_N$ 的 Euler 乘积 |
| `Contour.lean` | 10 | 核函数与 $H(n)$ 的界 |
| `Quant.lean` | 9 | $B_m$ 与量化 |

## 二、怎么构建

```bash
cd lean/paper
export PATH=~/.elan/bin:$PATH
LAKE_JOBS=6 lake build          # 9995 jobs，绿色
```

## 三、怎么审计

```bash
cd lean && python3 audit_all.py
```

审计检查两件事：

1. **禁用构造**：`sorry`、`admit`、`axiom`、`native_decide`、`unsafe` —— 必须为 `none`
2. **公理依赖**：每条定理只允许 `propext`、`Classical.choice`、`Quot.sound`

## 四、论文 → Lean 的对应关系

| 论文中的东西 | Lean 中的东西 | 状态 |
|---|---|---|
| 命题 3.5 的 $e^s$ 项 | `linear_count_asymptotic` | 完整 |
| 命题 3.5 的 $e^{2s}$ 精确计数 | `card_pairsUpTo_eq` | 完整，312 组暴力比对 |
| 命题 3.5 的 $e^{2s}$ 渐近 | `count_asymptotic_error` | 完整，含显式误差项 |
| 定理 7.1 的区间证书 | `Certified.lean` | 完整，三个 $N$ |
| 定理 5.1 的 Courant–Fischer 步 | `Variational.lean` | 完整 |
| Lemma 4.1（$K_-$） | `KBlock.lean` 等 | 完整闭合 |
| Lemma 5.2（等距） | `Operator.lean` 等 | 完整闭合 |
| 命题 3.2（正性） | `QuadForm.lean` 等 | 完整闭合 |
| 命题 4.5（$E_N$ 组装） | `ENConcrete.lean` | 完整（以 (2.12) 右端为定义）|
| 命题 4.4 的右端全纯性 | `PNHol.lean` 等 | 完整 |
| (2.12) 恒等式本身 | — | **未形式化** |
| Lemma 3.4（零点计数） | `Lemma34Hyp/Zchi/Identity/ZeroGrowth` 等 21 模块 | **已完成 (3.6)/(3.8)/(3.9)**（2026-12-03；余论文引用 `Lemma33Data`/`heuler`，见 `docs/LEMMA34-STATUS.md`） |
| Lemma 7.2 的 (7.8)（H̃0 的单轮廓表示） | `Htilde0_eq_contourRHS_complete`（MellinPow35）、`Htilde0_eq_contourRHS_model`（MellinBundle） | **完整**（仅论文模型假设）|
| Lemma 7.2 的 (7.9)(7.12) 与 Lemma 7.1 | — | **未形式化** |
| 命题 7.4（精确平方范数） | `RieszDirichletEnergy.riesz_contour_norm_eq_energy` 给出边界范数恒等式；`RieszEnergyBound.riesz_contour_norm_le_exp_two` 给出 (7.15) 的上界 `Q_N <= e^2/(2 pi) * ∫ u^3 (d/du)(phi/sqrt u)^2` | **部分**：恒等式已有，(7.15) 的上界已形式化；未加权能量积分可积性已由 `RieszEnergyBound.riesz_energy_integrable` 从光滑紧支撑推出，加权积分仍作为显式假设 |
| Hexagon 定理 6.1 | `MatrixElementIdentity` | **只是陈述的定义，不是定理** |
| Lemma 7.2 (7.4)(7.11)(7.10)(7.7 第一式) | `Beta5.lean` | **已完成 22 条定理** |
| Lemma 7.2 (7.7) 第二式 | — | 缺 Mathlib 半直线 Beta 积分，协议已写（`lean/BLOCKERS.md`）|
| Lemma 7.2 (7.8)(7.9)(7.12) | — | 需 Mellin 反演与轮廓移动，未开始 |

## 四之二、GRH 是引入的，不是假设

`lean/paper/src/GRHAvailable.lean` 引入 `lean/grh-lean/grh-compact` 的五条定理：

  grh_riemannHypothesis        : RiemannHypothesis
  grh_riemannZeta_zeros        : RiemannZetaZerosOnLine
  grh_dirichletL_zeros         : DirichletLZerosOnLine
  grh_dirichletL_nonvanishing  : DirichletLNonvanishingRightOfHalf
  grh_primitive_dirichletL_zeros : PrimitiveDirichletLZerosOnLine

在那里跑 `lake env lean scripts/PrintAxioms.lean`，五条定理的公理依赖都是
`[propext, Classical.choice, Quot.sound]`，没有 `sorryAx`。陈述本身是标准的：
`RiemannHypothesis` 就是「非平凡零点都在 Re s = 1/2」，`DirichletLZerosOnLine`
是对所有 N、所有 χ 一致的 GRH(N)。

所以从这一条开始，Li–Liu 的假设里 GRH(N) 不再是假设。

## 五、**没有**形式化的（以及为什么）

这不是遗漏，是边界。每一条都记在 `lean/VERIFICATION.md` 与 `lean/BLOCKERS.md`。

1. **Li–Liu 主定理** —— 需要 (2.12)、Lemma 4.3 的延拓、§5–6 的轮廓积分、§7 的 Hardy 空间理论（Mathlib 里都没有）；Lemma 3.4 已于 2026-12-03 完成形式化，见 `docs/LEMMA34-STATUS.md`
2. **Hexagon 的定理 6.1** —— `quadMatrix` 只到算术侧；把它与算子二次型等同是未形式化的部分
3. **无条件化** —— 会把条件性证明变成哥德巴赫猜想的证明；这是数学事实，不是努力问题

## 六、找错误的方法

这个项目里最有用的两次发现都不来自 Lean：

- **命题 3.5 的常数 $3/8$ 是错的**，正确是 $1/2$ —— 靠手算加四组数值（$N=2003,2310$，比值收敛到 0.4994）
- **`commit.sh` 只 stage `lean/`** —— 靠 `git status` 发现论文修正从未提交

理由很简单：证明助手检查的是「证明证了那个陈述」，不是「那个陈述是想要的」。所以每个数值断言都要有独立的枚举核对；本仓库里这样的脚本在 `lean/paper/scripts/`。

## 七、论文里的形式化说明

`docs/paper/main.tex` 末尾新增一节 Note on the formalisation（25 页版），措辞保守：

- 说明 $\GRH(N)$ 在形式化里是定理而非假设，指向 `GRHAvailable.lean` 与 `lean/grh-axioms.txt`；
- **明确两条保留**：公理审计说明「证明证了那个 Lean 陈述」，不说明「那个陈述是想要的」；
  本论文自身的数学**没有被改动**，仍然有条件。