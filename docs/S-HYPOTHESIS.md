# 假设 (S)：它到底是什么，缺什么

## 原始算子的检验条件（2026-12-07）

`liLiu_some_S_iff_negative_frequency_tests` 证明，存在使原始 $(S)$ 成立的宽度 $h$，当且仅当对每个 $ε>0$ 和所有充分大的偶数 $N$，每个角频率支撑在 $(-∞,-\log(N/2)]$ 的原始 Hardy 向量 $v$ 均满足 $\|T_Nv\|≤ε\,\mathfrak S(N)\|v\|$。模数门槛对所有这些输入一致，输出使用完整 Hardy 范数。待证的是这个一致衰减估计。[Lean 定理与支撑判据](../lean/paper/src/LiLiuOneSided.lean)

在物理坐标 $u=e^{-\tau}/N$ 下，$P_I$ 表示坐标区间 $I$ 的 Hardy 投影。对所有充分大的偶数 $N$、$1/2<B\le N$、$0<\rho\le1/8$，有小坐标输出界 $\|P_{(0,\rho]}T_NP_{[1/2,B]}\|/\mathfrak S(N)\ll\sqrt B\bigl(\sqrt\rho+N^{-1/4}(\log N)^2\bigr)$。证明使用已有的矩阵元恒等式和半模数零压缩，再用上界筛统一估计素数对。[小坐标输出估计](S-SMALL-OUTPUT.md)

小坐标输出与任意大坐标输入的配对也有精确的累计源范数公式。它给出扩展到第 64 个移位的连续认证，并在 Dirichlet GRH 下统一控制这一输出块见到的极远输入。[累计源与大坐标输入](S-OUTER-GAPS.md)

## 一、Lean 里的定义

`lean/paper/src/Paper.lean`：

```lean
def IsS (c eta : ℝ) : Prop := c ≤ Theta eta
def IsR (c : ℝ) : Prop := c ≤ 1
theorem IsR.toIsS (h0 : 0 < eta) (h1 : eta < 1) (hR : IsR c) : IsS c eta
```

其中 `Theta eta = 1 / (2 * sqrt (eta * (1 - eta)))`。

## 二、它的精确强度（已证）

`lean/paper/src/Critical.lean`：

```lean
theorem le_Theta_iff_le_tMax (hc : 0 < c) (ht0 : 0 < t) (ht : t ≤ 1/2) :
    c ≤ Theta (t ^ 2) ↔ t ≤ tMax c
```

而 `tMax c = min (1/2) (tUncapped c)`，`tUncapped` 是 `c` 的一个显式闭式。
在 `c ≤ 2/√3` 时 `tMax c = 1/2`（即 (S) 自动成立），在 `c > 2/√3` 时 `tMax c = tUncapped c`。

**本轮新增**（同一个文件）：

```lean
theorem IsS_iff_le_tMax (hc : 0 < c) (ht0 : 0 < t) (ht : t ≤ 1/2) :
    IsS c (t ^ 2) ↔ t ≤ tMax c
```

对单个模数，剩余检验是标量不等式 `t ≤ tMax c`。渐近谱假设要求选出同一个容许函数 $h$，使相应条件对所有充分大的偶数成立。

## 三、三个具体模数上的 (R)

对 $N=90014,90026,40022$，整数区间程序用归档窗口计算出 $Q_N>\delta_N$。Lean 已验出这三个窗口都满足 $Q_N\le\|T_N\|$。完整整数端点、各项 Lean 证书进度见 [第 7 节复核记录](REMAINING.md#第-7-节三个固定窗口的整数复核)。

这三个有限见证检验从 $N>e^{10}$ 开始的逐点断言。对于起点未知的原始渐近 (R)，`liLiu_not_eventual_R` 另行给出了反证，`liLiu_cofinal_norm_growth` 在任意大的偶数上给出原算子的范数下界。[Lean 声明](../lean/paper/src/LiLiuSpectral.lean)

## 四、要证明 (S) 需要什么（这才是"难的那一步"）

算术级数上的单点计数与谱界所需的两点相关之间仍有差距。项目笔记分析了分布水平估计对正负移位之差给出的误差。[算术估计的比较](T轮-结构结果.md)

在固定的依赖和本项目的 GRH 定理下，`liLiu_some_S_iff_discrepancy` 给出了精确的等价条件。对每个 $\varepsilon>0$，须存在 $N_0$，使每个偶数 $N\ge N_0$ 在规定的尺度 $k(N)$ 上，对所有容许的实测试函数都满足 `ScaleBound N (scale N) (ε * singularSeries N)`。Lean 也证明了依赖中每个预先指定的对数宽度 `prescribedH j` 都失败。任意容许宽度的存在性仍待解决。[等价定理与宽度反例](../lean/paper/src/LiLiuSpectral.lean)

## 五、Li–Liu 主定理的逻辑方向

论文引用的 Li–Liu 结果从 GRH 和谱条件推出充分大偶数的 Goldbach 表示。固定依赖中的 GRH 声明已经通过公理审计并由 `GRHAvailable.lean` 引入。谱条件还涉及同一个随 $N$ 趋于无穷的函数 $h(N)$ 以及由它确定的 $\eta_N$。

只要 $0<\eta_N<1$，Lean 定理 `IsR.toIsS` 就给出 $(R)_N\Rightarrow(S)_N$。因此在该定义域内，$(S)_N\lor(R)_N$ 与 $(S)_N$ 等价。`liLiu_main_asymptotic` 已给出原始加权渐近式。`liLiu_prime_pairs_of_some_S` 和 `liLiu_eventual_goldbach_of_some_S` 已从一个容许宽度的谱条件推出定量素数对下界及充分大偶数的 Goldbach 表示。无条件结论仍缺上述宽度的存在性，或等价的一致算术估计。[主定理及素数对推论](../lean/paper/src/LiLiuMain.lean)

## 六、数值线索（非证明）

本轮在六个模数上做了联合“固定频带 + $u^\perp$”实验：在 $A=2$、$T=20$、$dt=0.1$ 的离散 Hardy 模型上，跨阈值跨块保留了仅去掉 $u$ 时的 90.2%–98.9%；对完整跨块的最优奇异向量对，$P$ 给出主要带符号贡献，$D$ 的实部配对绝对值至多约 $2.4\times10^{-4}$。精确消去 $K$ 的配对后仍保留 97.5%–99.998% 的信号。这些是数值结果，不是 $S$ 或 $D$ 秩一的 Lean 证明；脚本、CSV 和矩阵哈希见 [联合实验记录](../experiments/joint_d_rank/README.md)。

进一步把最优左奇异向量换成固定的光滑输出窗 $f\subset(0,1/2)$，并在 $(1/2,1)$ 内用 Green 公式优化输入窗后，$N=90014,90026$ 的归一化矩阵元只保留离散最优的 0.25%–0.27%；放宽输入支撑到 $[1/2,1.89]$ 也只到 0.34%–0.79%。但这还不能推出最优输出方向强依赖 $N$：把两个模数的最优输出方向按 $u=e^{-\tau}/N$ 互换后，双向仍保留约 75%，单向量重叠约 0.725，前 2–3 维子空间的主夹角余弦约 0.70–0.81，更像共同低维输出子空间内的部分重叠；“同一空间内旋转”仍是待检验假设。按物理 Riesz 窗口 $V_f$ 直接测量，旧 bump 在前三个输出方向上的投影仅 0.071–0.079；用 $(0,0.1)$ 内五个光滑 bump 拟合一个冻结的实窗后，训练模数上的零 $K$ 保留率为 17.8%，留出的 40022 上为 24.8%，仍明显低于 75%。见 [固定窗实验](../experiments/fixed_window/README.md)、[输出方向搬运](../experiments/output_transport/README.md) 与 [光滑窗拟合](../experiments/smooth_window/README.md)。

