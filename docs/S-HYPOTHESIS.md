# 假设 (S)：它到底是什么，缺什么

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

这就是 (S) 的**可攻击形式**：除了一个标量不等式 `t ≤ tMax c`，什么都不剩。

## 三、(R) 已经被证伪

`IsR c` 就是 `c ≤ 1`。本仓库的区间算术（`Certified.lean`）在 $N=90014$、$90026$、$40022$
三个模数上给出 `c > 1` 的证书，余量分别是 32.54%、13.92%、0.329%。所以 `(R)` 在论文
自己的范围 $N>e^{10}$ 内**是假的**。

于是 Li–Liu 的析取 `(S) ∨ (R)` 塌缩成 `(S)` 一条。

## 四、要证明 (S) 需要什么（这才是"难的那一步"）

本仓库的结论（见 `README.md` 与 `docs/T轮-结构结果.md`）：

> **没有任何 level-of-distribution 假设蕴含 (S)**；需要的是一条**两点 $\Lambda\Lambda$ 相关估计**。

意思是：$\bar c$ 不是"分布足够好"这类假设的推论。要证 (S)，必须直接估计
$\sum_{n} \Lambda(n)\Lambda(n+h)$ 型的**两点相关**，这是 parity barrier 那一类问题。

**边界要说清楚**：这排除了 LoD 这一**类**输入，**没有**证明 (S) 不可证。全新思路不被排除。

## 五、为什么 (S) 等价于目标本身

Li–Liu 的定理是 `GRH(N) ∧ ((S) ∨ (R)) ⟹ Goldbach`。现在：

| 条件 | 状态 |
|---|---|
| `GRH(N)` | **已证**（`lean/grh-lean/grh-compact`，公理审计见 `lean/grh-axioms.txt`），并已引入 `lean/paper/src/GRHAvailable.lean` |
| `(R)` | **已证伪** |
| `(S)` | 未证未否证 |

所以定理形状变成 `(S) ⟹ Goldbach`。**证 (S) 就是证 Goldbach**（在 GRH 之下）。
这不是"不可能"，是"S 就是目标的另一种写法"。
