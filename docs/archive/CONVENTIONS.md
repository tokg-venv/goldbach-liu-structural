# CONVENTIONS — Li–Liu 算子研究（共享约定）

工作目录：~/ai编程项目/AI编程项目/证明哥德巴赫猜想（下称根目录）
Python：`./.venv/bin/python`（已装 numpy / scipy / mpmath）

## 0. 必读
1. `研究简报2-谱假设攻坚.md`：已有结论、已验证公式、关键数值
2. `研究报告-条件性哥德巴赫.md`：论文事实核查与路线分级
3. `ll_core.py`：**共享数值核心**（先跑 `python ll_core.py` 自检，必须 ALL PASS）

## 1. 记号（与论文一致，务必对齐）

- 目标偶数 N，取 N = 2p（p 素），模 N 的奇 Dirichlet 特征 ↔ 模 p 的奇特征。
- 条带 S = { alpha < Re s < beta }，论文取 beta = 1/8，alpha_N = 1/log N；
  数值实验里 alpha 是自由参数（因为 alpha_N=1/logN 在两三百的 N 上会让条带退化）。
- g_chi(s) = (L'/L)(1/2+s, chi) —— 注意论文的 s 就在条带里，所以 1+s 出现在核里。
- P_N(s, zbar) = (2/phi(N)) * sum_{chi odd} g_chi(s) * conj(g_chi(z))
- D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}（注意：N 偶 ⇒ 排除 p=2 的全部幂）
- S(N) = 2 C2 prod_{p|N,p>2} (p-1)/(p-2)，C2 = 0.66016...
- PN(w) = prod_{p>2, p nmid N} (1 + p^{-w}/(p-2))  （欧拉乘积，和算子 P_N 同名，注意区分）
- K_N(s,z) = N^{-s-z} S(N) zeta(s+z) PN(s+z) K_-(s,z)，见 ll_core.K_N_beta
- 算子（论文 2.17）：(T_N h)(s) = ∫_{Gamma_N} E_N(s, zbar)/((1+s)(1+zbar)) h(z) |dz|
- 残差：E_N(s,z) = P_N(s,z) - D_N(s+z) - K_N(s,z)
- 目标量：G(N) = (1/N) sum_{n+m=N,(nm,N)=1} Lambda(n)Lambda(m) phi(n/N) phi(m/N)
- 核心恒等式（论文定理 7.1）：c_phi S(N) - G(N) = <T_N v_N, v_N>, c_phi = ∫_0^1 phi^2

## 2. 已知数值（可直接引用，不要重复算）

- D_N(2σ) = 1/(4σ²) + O(1)（论文 A.9，已验证）
- K_N(s,sbar) = -1/(4σ²) + c/σ + O(1)，c ≈ 1.05（本轮新结果）
- 因此 E_N(s,sbar) = P_N(s,sbar) - 1.05/σ + O(1)
- PN(w) ~ c0/w，c0 ≈ 0.78（w→0）
- tr P_N ≈ (π log N / 4)/α；论文归一化下 ≈ 0.785 (log N)^2（与论文 (log N)^2 同阶）
- 有效秩 ≈ 0.47/α；||P_N|| ≈ 1.7 log N（论文归一化）
- ||P_N|| 在 α∈[0.035,0.10]、N=194 上从 16.2 → 10.6

## 3. 数值约定

- 截断高度 T、步长 dt：核在 t 方向的尺度是 α，所以 dt ≲ α/2；权重 1/(1+t²) 让 T≈10/α 以上可截断。
- 离散化算子：网格点 s_i，权重 w_i = dt；
  (Th)(s_i) ≈ Σ_j dt · K(s_i, z_j) h(z_j)，K = E_N(s_i, zbar_j)/((1+s_i)(1+zbar_j))
  ⇒ 离散矩阵 M_ij = sqrt(dt_i dt_j) K(s_i,z_j)，||T|| ≈ σ_max(M)（扭曲内积已吸收）。
- P_N 部分是**精确低秩**：P 的矩阵 = (2/phi) A A^H，A[:,i] = g_chi(s_i)/(1+s_i)。
- D_N 只依赖 w = s_i + conj(z_j)，是 Toeplitz（只依赖 t_i - u_j 和 Re w），只需算 3×(2nt) 个值。
- K_N 依赖 s 与 zbar 的可分离因子 + w（见 ll_core.K_N_beta），可批量算。

## 4. 纪律

- **只在分配给你的目录里写文件**；不要修改 ll_core.py、两份报告（如需修改，在自己的报告里说明）。
- 每个数值结论都要给可复现脚本 + 数值稳定性检查（改变 dt/T 结果不变）。
- 报告里区分「已验证」「数值证据」「推测」。
- 不要跑 Lean 编译；单次计算超过 ~5 分钟请用后台 job。
