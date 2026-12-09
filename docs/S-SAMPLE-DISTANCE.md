# 固定采样距离下的四素数主项

固定第二个 bump $f$、$K=\lfloor N^{1/5}\rfloor$ 与大移位 $L=\max(9,\lceil K/2\rceil)$。将 [中心化分支](S-CENTERED-BRANCHES.md) 在物理坐标中写成有符号测度

$$
\nu_{h,s}=\frac{\sqrt h}{N\mathfrak S(N)}
  \sum_{(m,N)=1}\Lambda(m)\Lambda(hN+sm)f(m/N)\delta_{m/N}
  -\sqrt h\,\frac{\mathfrak S(hN)}{\mathfrak S(N)}f(x)\,dx.
$$

在 $|x-y|\in I$ 且 $x\ne y$ 的区域内积分 $d\nu_{h,s}(x)d\nu_{l,t}(y)$，再乘对角或滞后项的权重与符号。连续模型在 $x=y$ 上无质量，所删的只有原子乘积 $m=m'$。该删项在有限模数上仍可能比最终抵消残量大。[距离证书](../experiments/fixed_window_scan/README_BUMP2_SAMPLE_DISTANCE.md)

## 各固定距离段的奇异级数主项相消

令 $r=m'-m\ne0$，$|r|<0.009N$。对 $(h,l,s,t)$ 固定，将四个素数条件写成关于 $m$ 的四个一次式，其根为

$$
0,\quad -s hN,\quad -r,\quad -r-t lN.
$$

这些根各不相同。对素数 $p$，记两支在各自变量中的禁类集合为 $\Omega_1=\{0,-s hN\}$、$\Omega_2=\{0,-t lN\}$，令 $\nu_i=|\Omega_i|$，并将四素数局部因子除以两个二素数局部因子。所得比值为

$$
J_p(r)=\frac{1-(\nu_1+\nu_2)/p+c_p(r)/p}{(1-\nu_1/p)(1-\nu_2/p)},
\qquad c_p(r)=|\Omega_1\cap(\Omega_2-r)| .
$$

对 $r$ 模 $p$ 平均，$c_p(r)$ 的均值为 $\nu_1\nu_2/p$，因此 $J_p$ 的均值恰为 1。写 $u_p=J_p-1$。对 $p\ge5$，有 $u_p(r)=O(p^{-2}+c_p(r)/p)$，且 $\sum_{r\bmod p}|u_p(r)|\ll p^{-1}$。$p=2,3$ 也满足后一个界，因偶数 $N$ 使分母一致非零，这两个素数只改变绝对常数。

对平方自由 $d$ 设 $u_d=\prod_{p\mid d}u_p$。当 $d>1$ 时，这个周期函数的均值为零，且 $\sum_{r\bmod d}|u_d(r)|\le C^{\omega(d)}/d$。给任意有界变差的权重 $g(r/N)$，$d\le N$ 的非恒定项经分部求和后的总平均误差为

$$
\ll\frac{\|g\|_\infty+\mathrm{TV}(g)}{N}
\sum_{d\le N}\frac{\mu^2(d) C^{\omega(d)}}d
\ll (\|g\|_\infty+\mathrm{TV}(g))\frac{(\log(2N))^C}{N} .
$$

剔除 $r=0$ 只需令该点的权重为零，其变差增量有相同界。处理 $d>N$ 时，令 $\Delta(r)$ 为四个差 $r-v$ 的乘积，其中 $v$ 遍历 $\Omega_2-\Omega_1$ 对应的四个整数差，重复值照计。每个 $v$ 均为 $N$ 的倍数，所以 $\Delta(r)\ne0$ 且 $|\Delta(r)|\le N^{O(1)}$。若 $p\nmid\Delta(r)$，则 $c_p(r)=0$。对固定 $0<\gamma<1$，

$$
\sum_{d>N}|u_d(r)|\le N^{-\gamma}\prod_p(1+p^\gamma|u_p(r)|)
\ll_\gamma N^{-\gamma}\prod_{p\mid\Delta(r)}(1+C p^{\gamma-1}).
$$

最后的有限乘积对每个 $\eta>0$ 都是 $O_\eta(N^\eta)$，只需将每个充分大的素数因子界为 $p^{\eta'}$，再用 $|\Delta(r)|\le N^{O(1)}$。取 $\gamma$ 充分接近 1，得到对每个 $\varepsilon>0$ 一致成立的距离平均

$$
\frac1N\sum_{r\ne0}g(r/N)\prod_p J_p(r)
 = \int g(u)\,du+O_{g,\varepsilon}(N^{-1+\varepsilon}).
$$

这里 $g$ 支撑在 $[-0.009,0.009]$。对距离段 $I$，用 $g(u)=\mathbf 1_{|u|\in I}\int f(x)f(x+u)\,dx$ 即可。归一化的四素数主项因此等于两支模型在该距离段的乘积积分，误差为 $O_{f,\varepsilon}(\rho_N(h)\rho_N(l) N^{-1+\varepsilon})$，其中 $\rho_N(h)=\mathfrak S(hN)/\mathfrak S(N)$. 用 $w_l\sqrt{hl}\ll K^{-1}$、$\sum_{h\le 2K}\rho_N(h)\ll K$，这项误差对每个滞后段合计为 $O_{f,\varepsilon}(K N^{-1+\varepsilon})$，趋于零。这个结论控制奇异级数主项，实际加权四素数计数相对于主项的误差仍需估计。

## 无条件可删除的窄距离带

固定非零 $r$，上面四个互异的根给出四维上界筛。在 $m$ 的长度 $O(N)$ 的区间内，素数项有

$$
\ll \frac{N}{(\log N)^4}\prod_{p\mid\Delta_*(r),\ p\ge5}(1+C/p)
$$

个，其中 $\Delta_*$ 是四个根的全部两两差之积。这里可直接沿用 [Selberg 上界筛](S-SMALL-OUTPUT.md#两个线性式的统一上界筛)。删去 $p=2,3$，禁类数一般为 4，只有整除 $\Delta_*$ 的素数使它减小。筛权误差仍可用 $|\lambda_d|\nu(d)\le d^3$，而下界筛因子由 Mertens 的四次方得到。因 $\Delta_*\ne0$ 且 $|\Delta_*|\le N^{O(1)}$，乘积为 $O((\log\log(3N))^C)$。例如先取 $p\le\log N$ 用 Mertens，再用 $|\Delta_*|$ 的约束控制更大的素数。四个因子中有非素数素数幂的 $m$ 至多 $O(\sqrt N)$ 个，按幂指数和区间中的根函数估计，与对数权重合计为较小误差。

所以在宽度 $\delta$ 的距离段内，归一化的原子乘积绝对总量至多 $O_f((\delta+N^{-1})(\log\log(3N))^C)$。原子与连续模型的混合项、纯模型项也满足这一型的界，直接用连续窗口在宽度 $\delta$ 内的积分上界及两支的单独筛界即可。再对移位求和，整个对角项的窄带上界是 $O_f((\delta+N^{-1})(\log\log(3N))^C)$，每个滞后段是 $O_f(K(\delta+N^{-1})(\log\log(3N))^C)$。例如 $\delta=N^{-1/5-\eta}$ 时两者都趋于零。固定宽度距离段上的中心化四素数误差尚未证出趋零。上述推导尚未形式化为 Lean。

固定宽度下，Dirichlet GRH 还能证明移位对角内实际计数与模型的两项混合误差趋零。固定滞后段的带符号总和也有共同模型的精确相消。[实际计数误差的归约](S-SAMPLE-DISTANCE-ERROR.md)
