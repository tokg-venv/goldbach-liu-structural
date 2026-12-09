# 固定采样距离上的实际计数误差

沿用第二个 bump $f$、$K=\lfloor N^{1/5}\rfloor$ 和 $L=\max(9,\lceil K/2\rceil)$。令 $I$ 为固定的采样距离段，$J_I=\iint\mathbf 1_{|x-y|\in I}f(x)f(y)\,dx\,dy$。本笔记在 Dirichlet GRH 下消去整个移位对角中的实际计数与连续模型混合误差，同一界适用于足够少的一组滞后。原始四素数计数的误差仍须另行估计。前一轮的局部主项匹配是无条件结果。[局部主项匹配](S-SAMPLE-DISTANCE.md)

## 中心化素数对可在移位同余类中求和

对固定的有界变差权重 $g$，支撑包含在原 bump 区间，定义

$$
Q_s(h;g)=\frac1{N\mathfrak S(N)}\sum_{(m,N)=1}\Lambda(m)g(m/N)\Lambda(hN+sm),
\quad E_s(h;g)=Q_s(h;g)-\rho_N(h)\int g,
\quad \rho_N(h)=\frac{\mathfrak S(hN)}{\mathfrak S(N)}.
$$

记 $\lambda=\log(2N)$。在 Dirichlet GRH 下，对 $1\le d,T\le2K$、任意整数 $r$、任一符号 $s$，有一致界

$$
\left|\sum_{\substack{1\le h\le T\\h\equiv r\pmod d}} E_s(h;g)\right|
\ll_g \sqrt T\,\lambda^{5/2}.
\tag{1}
$$

取 $q=dN$。移位同余类把第二个素数送入模 $q$ 的剩余类 $rN+sm$。因 $m/N\le0.01$，取截断 $Y=(T+1/2)N$，恰好包含所需的 $h$，以及当 $r=0$ 模 $d$、$s=+1$ 时需要剔除的 $h=0$ 项。后一项归一化后为 $O_g(\lambda)$。

若 $(rN+sm,q)>1$，有 von Mangoldt 质量的 $hN+sm$ 必为基素数整除 $q$ 的素数幂。每个这样的整数对给定符号至多由一组 $(h,m)$ 产生，因为 $m$ 的范围短于 $N$。这些项归一化后为 $O_g(N^{-1}\lambda^3)$。在其他剩余类上用模 $q$ 的字符正交。把 $\Lambda(m)g(m/N)$ 乘以 $\overline{\chi(rN+sm)}$ 后的和记为 $A_\chi$，并保留两条互素限制。因 $m\mapsto rN+sm$ 在此区间内模 $q$ 单射，

$$
\frac1{\varphi(q)}\sum_\chi |A_\chi|^2\ll_g N\lambda.
$$

用 GRH 的非主字符前缀界 $|\Psi_\chi(Y)|\ll\sqrt{NT}\lambda^2$，经 Cauchy–Schwarz 并除以 $N\mathfrak S(N)$，得到 (1) 的右侧。因此只需核对主字符。

主字符在 $m$ 侧的额外筛选如下。对 $p\mid d$ 且 $p\nmid N$，若 $p\mid r$，被删剩余类是零类；若 $p\nmid r$，被删的是一个非零类。零类上的素数幂总质量为 $O_g(\lambda^2)$。对非零类作容斥，每个子集给出一个与模数互素的剩余类。GRH 下的素数定理经分部求和给出

$$
A_{\chi_0}=N\left(\int g\right)\theta+O_g(\sqrt N\lambda^2\,2^{\omega(d)}),
\qquad \theta=\prod_{p\mid d,\ p\nmid N,\ p\nmid r}\frac{p-2}{p-1}.
$$

因此算术主项为 $(T/d)(\int g)\,q\theta/(\varphi(q)\mathfrak S(N))$。用 $\Psi_{\chi_0}(Y)=Y+O(\sqrt{NT}\lambda^2)$、$2^{\omega(d)}\ll_\epsilon N^\epsilon$ 和 $T\le2N^{1/5}$，主字符估计的剩余误差可吸收入 (1)。

模型端将 $\rho_N(h)$ 展开为 $\sum_{a\mid h}c_N(a)$，其中只用与 $N$ 互素的奇平方自由数，$c_N(a)=\prod_{p\mid a}(p-2)^{-1}$。条件 $a\mid h$ 与 $h\equiv r\pmod d$ 相容当且仅当 $(a,d)\mid r$，此时密度为 $(a,d)/(ad)$。计数误差总和为 $O(\log(2T))$，补全 $a>T$ 的尾和也在此界内，因为 $(a,d)/d\le1$ 且 $\sum_{a\le X} c_N(a)\ll\log(2X)$。主系数逐素数为

- 若 $p\nmid dN$ 且 $p>2$，因子是 $1+1/[p(p-2)]$。
- 若 $p\mid d$、$p\nmid N$，因子在 $p\mid r$ 时为 $(p-1)/(p-2)$，在 $p\nmid r$ 时为 1。

这些因子的积恰为 $q\theta/(\varphi(q)\mathfrak S(N))$，与算术主项相同。这证明了 (1)。

## 固定采样距离下，混合误差的衰减

令 $G_I(x)=\int\mathbf 1_{|x-y|\in I}f(y)\,dy$，$g_I=fG_I$，则 $\int g_I=J_I$。$g_I$ 的上界与总变差对距离段端点一致有界。展开原子乘连续模型时，产生的实际误差恰为 $E_s(h;g_I)$ 乘另一移位的 $\rho_N(l)$。从 (1) 展开另一移位的因子，有

$$
\sup_{U\le V\le2K}
\left|\sum_{h=U}^{V}\rho_N(h+\ell) E_s(h;g_I)\right|
\ll_f \sqrt K\lambda^{7/2}
\tag{2}
$$

一致适用于非负滞后 $\ell$ 且 $h+\ell\le2K$。原因是 $d\mid h+\ell$ 给出 $h\equiv-\ell\pmod d$，再对 $\sum_{d\le2K}c_N(d)\ll\lambda$ 求和。反向混合项同理，用 $h+\ell$ 作求和变量，剩余类改为 $\ell\pmod d$。

固定 $\ell$ 时，移动带权重 $w_{h+\ell}\sqrt{h(h+\ell)}$ 的边界值与总变差为 $O(K^{-1})$。分部求和得到每个滞后的混合误差 $O_f(K^{-1/2}\lambda^{7/2})$。因此移位对角（$\ell=0$）的两项实际计数乘模型误差趋零；对任意 $o(\sqrt K/\lambda^{7/2})$ 个滞后，也能统一求和得到 $o(1)$。固定归一化滞后段通常有 $\asymp K$ 个整数滞后，这个逐滞后界不足以控制各符号组的混合误差。对最终的四符号带符号总和，共同模型在每个 $(h,l,x,y)$ 上精确相消，混合项整体直接消失。

## 剩余的四素数误差

记 $R^\ne_{h,l;s,t}(I)$ 为除以 $N^2\mathfrak S(N)^2$ 的实际加权四素数和，只取 $m\ne m'$ 且 $|m-m'|/N\in I$。令 $M^\ne_{h,l;s,t}(I)$ 为 [距离平均](S-SAMPLE-DISTANCE.md) 中的四素数奇异级数主项，采用相同归一化。周边两项的主权重与 $\rho_N(h)\rho_N(l)J_I$ 匹配。结合 (2)，每个符号组的中心化移位对角精确归约为

$$
\sum_{L\le h<2K}w_h h\bigl(R^\ne_{h,h;s,t}(I)-M^\ne_{h,h;s,t}(I)\bigr)+o(1)
$$

再乘相应的符号 $st$。在两个固定短移位滞后段的带符号总和里，混合项精确相消，剩余为

$$
\sum_{\substack{L\le h<l<2K\\(l-h)/K\text{ 在指定滞后段}}}
2w_l\sqrt{hl}\sum_{s,t}st\bigl(R^\ne_{h,l;s,t}(I)-M^\ne_{h,l;s,t}(I)\bigr)+o(1).
$$

这些式子还可无条件删去非素数的素数幂。每支中至少一个因子为真素数幂的采样至多 $O(\sqrt N)$ 个，其归一化质量为 $O_f(N^{-1/2}\lambda^2)$；另一支的全部归一化质量由上界筛控制为 $O_f(E(h))$。在任意距离段上用这些正质量作上界，再对移位求和，去除素数幂的误差至多 $O_f(KN^{-1/2}\lambda^2)=o(1)$。后续真正需要的是四个不同的普通素数所产生的加权误差。移位对角上平均 $o(1)$ 足够，固定滞后段上则需要带符号加权相消；逐移位对的统一 $o(K^{-1})$ 是后者的一个充分条件。

这一步证明了真实素数对的混合误差衰减，并将剩余估计明确落在实际四素数计数上。上述推导尚未形式化为 Lean。

在 Dirichlet GRH 下，对连续区间内的偶数模数取平均后，实际四素数误差在固定距离段上已有幂节省，涵盖移位对角和固定滞后段。原倍增族的逐点估计仍待解决。[稠密平均证明](S-FOUR-PRIME-DENSE.md)
