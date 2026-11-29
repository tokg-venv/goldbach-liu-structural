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
| 9 黑箱中 3 个完整闭合 | Lemma 4.1、Lemma 5.2、Prop 3.2 |

## 二、Lemma 7.2 的 (7.8)：卡在 Lemma 3.4

**已完成**：定义（`C0c`/`tildePhi`/`tildeC0`/`contour`）、Fubini 步、换元 $r=u+y$、
平移 Beta 积分、Mellin 反演（论文记号）。

**剩三步**，其中 A 与 C 已完成，只剩 B：

| 步 | 内容 | 缺什么 |
|---|---|---|
| A | 三角区域交换 | ✅ **已完成**（`integral_Ioi_triangle` + `integral_Ioi_Ioi_swap` + `setIntegral_Ioi_ite`）|
| B | **交换轮廓积分与实积分** | **需要 Lemma 3.4 的 (3.9) 绝对收敛界** |
| C | 内层 Beta 求值 | ✅ **已完成**（`integral_Ioo_beta`：$\int_0^r y^A(r-y)^Bdy=r^{A+B+1}B(A+1,B+1)$）|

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

## 五、如果要继续，最快的路径是哪条

按"每轮能推进多少"排序：

1. **(7.8) 的步 C** —— 一步可做完（内层 Beta 求值），但单独做出来**不闭合 (7.8)**
2. **(7.8) 的步 A** —— 三角交换，5–10 轮，与 (7.10) 同型
3. **Lemma 3.4** —— 解锁步 B 与其后一切，但需要零点计数，估计 30–60 轮且把握低

**这就是为什么当前停在这里**：第 2 步做完也不闭合，第 3 步是真正的大门。
