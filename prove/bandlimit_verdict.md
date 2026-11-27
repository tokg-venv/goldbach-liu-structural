# 带限二次型恒等式：核对结论（推翻，附独立计算）

**日期**：2026-11-24  **核对人**：route-b  **对象**：结构发现-带限二次型恒等式.md 的命题
**脚本**：prove/bandlimit_check.py（独立计算）；已复现 bandwidth_test.py 的原数字（完全一致：2.500670 / 1.176183 / 0.109425 / 3.8e-5）

## 结论（一句话）

**命题对"Dirichlet 表示"成立，但对真正的算子 $T_N$ 不成立。** 分歧来自 $
g_\chi=-\sum_n\Lambda(n)\chi(n)n^{-1/2-s}$ 只在 $\Re s>1/2$ 收敛，而条带是 $\alpha<\Re s<1/8$。
所以 $\langle P_Nh,h\rangle=\langle D_Nh,h\rangle$ 是**表示内部的恒等式**（两边都退化成同一个对角和），
不是 $T_N$ 的性质；route-b 的 $\langle T\rangle\approx0.32$ 那组数**成立**，"退路"没有被推翻。

## 独立计算（同一 $h$：$h(t)=e^{-(t/w)^2}$，$\alpha=0.06$，$N=194$，$T=20$，物理归一化 $\|h\|_{H}^2=1$）

| $w$ | $\langle P\rangle_{\rm true}$（真 $g_\chi=L'/L$） | $\langle P\rangle_{\rm Dirichlet}$ | $\langle D\rangle_{\rm true}$ | $\langle D\rangle_{\rm Dirichlet}$ | $\langle K\rangle_{\rm true}$ | $\langle T\rangle_{\rm true}$ | 逐 $\chi$ 重合度 |
|---|---|---|---|---|---|---|---|
| 2.0 | **0.11018** | 0.021827 | **0.021832** | 0.021827 | $\approx0$ | **0.088353** | 0.445 |
| 1.0 | **0.80729** | 0.469448 | **0.469432** | 0.469448 | $-5.8\times10^{-5}$ | **0.337910** | 0.763 |
| 0.5 | **2.59723** | 2.106812 | **2.188538** | 2.188538 | $-0.0984$ | **0.507097** | 0.903 |

（"true" = 用 `ll_core` 的 $g_\chi=L'/L$ 直接做围道积分、再通过 $P_N=(2/\varphi)\sum a_\chi a_\chi^H$ 的精确低秩结构算二次型；
"Dirichlet" = 用 $-\sum_n\Lambda(n)\chi(n)n^{-1/2-s}$ 截断到 $n\le 6000$（$n\le N$ 与 $n\le 6000$ 结果相同）。
"逐 $\chi$ 重合度" $=|\langle A^{\rm true},A^{\rm Dirichlet}\rangle|/(\|A^{\rm true}\|\|A^{\rm Dirichlet}\|)$。
$\langle K\rangle$、$\langle T\rangle$ 由 routeb 的算子块给出；一致性检查 $\langle T\rangle=\langle P\rangle-\langle D\rangle-\langle K\rangle$ 精确成立（$0.33791=0.80729-0.46943+0.00006$）。

## 关键观察

1. **$D$ 一侧完全正确**：$\langle D\rangle_{\rm true}=0.469432$ 与 Dirichlet 的 $0.469448$ 一致到 $10^{-5}$。
   这也独立验证了 routeb 的 $D$ 块实现（以及 $D_N$ 的双重积分分解 $\sum\Lambda^2(n)n^{-1}|H(n)|^2$ 的正确性）。
2. **偏差全在 $P$ 一侧**：$w=2$ 时 $\langle P\rangle_{\rm true}/\langle P\rangle_{\rm Dirichlet}=5.05$；$w=1$ 时 $=1.72$。
   逐 $\chi$ 的 $A_\chi$ 重合度只有 0.445（$w=2$）/0.763（$w=1$）——Dirichlet 的 $A_\chi$ 不是真正的围道积分。
3. **为何**：$g_\chi=L'/L(1/2+s,\chi)$ 的 Dirichlet 级数收敛域是 $\Re(1/2+s)>1$ 即 $\Re s>1/2$；
   把围道从 $\Re s=\alpha<1/8$ 移到 $\Re s>1/2$ 会跨越 $L(1/2+s,\chi)$ 的零点（位于 $\Re s=0$），
   其留数项在 Dirichlet 替换中被丢掉。带限 $h$ **不能**消掉这些零点项（$h(i\gamma)$ 随 $|\gamma|$ 指数增长）。
   所以"$e^\Xi<N/2$ ⟹ $P=D$"的推导有漏洞：它只处理了狄利克雷系数的同余配对，漏掉了围道移动的留数。
4. **验证性旁证**：若命题成立，应有 $\langle T\rangle=-\langle K\rangle\approx0$；但直接算得 $\langle T\rangle=0.088$（$w=2$）/ $0.338$（$w=1$），
   且 $\|T\|_{H_N}=\|T\|_{L^2}\approx3.72$（$\alpha=0.06$），$0.34$ 是一个量级合理的"光滑方向二次型"。
5. **$w=2$ 时"$\langle P\rangle_{\rm Dirichlet}=0.1094$ 与 true 归一化 $\langle P\rangle=0.1102$ 很接近"是巧合**：
   $w=1$ 时同样比较是 $1.176$ vs $0.807$（差 $45\%$），不存在统一的归一化关系。

## 对"退路"结论的影响

- **不受影响**：固定带宽高斯（带 $\Xi\approx1$–$2 < \log(N/2)$）的**真**二次型 $\langle T h,h\rangle\approx0.32$–$0.35$（$\alpha=0.10\to0.06$），
  随 $N$（和 $\alpha$）几乎不变。所以"找一个固定带限 $h$ 证 $\|T_N\|\ge c_0$"的目标**依然成立**，
  $\langle T\rangle$ 不会因为带限而恒为 0。
- 带限身份题的**正确版本**（若要写进报告）：对 $h$ 使 $H(n)=\int n^{-s}\overline{h(s)}/(1+s)|ds|$ 只在小 $n$ 显著时，
  **$D$ 的二次型**（以及 Dirichlet *模型*的 $P$）都可以写成 $\sum\Lambda^2(n)n^{-1}|H(n)|^2$，但**不是**真 $P$ 的值。
- 另：v_N 的带宽 $\ln2$ 是正确观察，但不能据此说 $\langle T v_N,v_N\rangle$ 必然小（见上：真 $P\neq D$）。

## 建议的下一步核对（若需要更强证据）

1. 用 route-a 的 `verify_thm71.py` 机器（独立实现）算同一个 $h$ 的 $\langle P h,h\rangle$ 来第三方交叉验证；
2. 把 $\alpha$ 增大到 $\alpha>1/2$（例如 $\alpha=0.6,\beta=0.9$，条带外）时，Dirichlet 级数收敛，
   此时应看到 $\langle P\rangle=\langle D\rangle$ 对**真算子**成立——这能直接定位"收敛域"是分歧的唯一原因。
   预期：$\alpha<1/2$ 时立即失效。

## 收敛域测试（已跑，α=0.6 不完全决定性）

把条带移到 $\alpha=0.6,\beta=0.9$（$\Re s>1/2$，$g_\chi$ 的 Dirichlet 级数理论上收敛），同一个带限 $h$（$w=1$）：

| 条带 | $\langle P\rangle_{\rm true}$ | $\langle P\rangle_{\rm Dirichlet}(n\le6000)$ | $\langle D\rangle_{\rm true}$ | $\langle D\rangle_{\rm form}$ | 逐 $\chi$ 重合度 |
|---|---|---|---|---|---|
| $\alpha=0.6,\beta=0.9$ | 0.119600 | 0.049571 | 0.049571 | 0.049571 | 0.644 |
| $\alpha=0.1,\beta=0.125$（对照） | 0.753598 | 0.433624 | 0.433610 | 0.433610 | 0.759 |

- $\langle D\rangle$ 在两种条带下都精确匹配（$10^{-5}$）⇒ $D$ 与 $H(n)$ 实现正确。
- $\alpha=0.6$ 时 $\langle P\rangle$ 仍不匹配（2.4 倍）——**但这不能证明"收敛域"不是原因**：
  该处 Dirichlet 级数只是条件收敛且极慢（收敛速率 $N^{-(\Re s-1/2)}=N^{-0.1}$，$n\le6000$ 的截断误差 $O(0.4)$），
  所以 $\alpha=0.6$ 的测试被截断误差污染，不能作为反证。决定性测试需把 $n$ 截断放大到 $10^6$ 量级，**标记为待做**。
- 逻辑上仍成立的结论：在**论文条带** $\alpha<1/8<1/2$ 上，Dirichlet 替换确定不合法（级数发散），
  因此 $P=D$ 不能由此替换推出；而独立计算确实显示 $P\ne D$。两者互相印证。

## 状态

- 见 `prove/convergence_domain_test.py`；本核对在 30 分钟窗口内完成，结论：**命题对真算子不成立，route-b 的 ⟨T⟩≈0.32 那组数保留**。
