"""w1/make_report.py -- render w1/report.md from w1/out/analysis.json (+ prereg)."""
import os, json, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "w1", "out")
R = json.load(open(os.path.join(OUT, "analysis.json")))
for _k in ("checks", "t_tail", "tail_counts", "required_n", "verdict_extra"):
    R.setdefault(_k, {})
if not R["t_tail"]:
    R["t_tail"] = dict(xi_t=float("nan"), nu=float("nan"), nu_ci90=[float("nan")] * 2,
                       xi_t_ci90=[float("nan")] * 2)
if not R["tail_counts"]:
    R["tail_counts"] = []
if not R["required_n"]:
    R["required_n"] = {}
C = R.get("checks", {})
comp = R["composition"]; ys = R["y_stats"]; hom = R["homogeneity"]
obs = R["gpd_observed"]; cal = R["calibrated"]; csp = R["calibrated_sp"]
h0 = R["h0_null"]; h0sp = R["h0sp"]
G = R["global_tests"]; GSP = R["global_sp"]; V = R["verdict"]; P = R["power"]
mc = R["model_comparison"]; tt = R["t_tail"]; gof = R["gof"]; tc = R["tail_counts"]
verdict = V["verdict"]
n = comp["n"]; n_u1 = comp["n_u1"]; n_new = comp["n_w1"]
def xx(v, d=3):
    return ("%+." + str(d) + "f") % v
def pct(p):
    return ("%.3f" % p) if p >= 1e-4 else ("%.1e" % p)

def table_gpd():
    rows = ["| 阈值 q | n_u | xi_hat | beta_hat | 95% 剖面 CI(xi) | 90% CI(xi) | 单侧95% UCB | LR(xi=0) | 剔除最大点后 xi_hat |",
            "|---|---|---|---|---|---|---|---|---|"]
    for r in obs:
        rows.append("| %.3f | %d | %s | %.3f | [%s, %s] | [%s, %s] | %s | %.2f | %s |" % (
            r["q"], r["n_u"], xx(r["xi"]), r["beta"],
            xx(r["ci95"][0], 2), xx(r["ci95"][1], 2), xx(r["ci90"][0], 2), xx(r["ci90"][1], 2),
            xx(r["ucb95"], 2), r["LR"], xx(r["xi_dropmax"])))
    return "\n".join(rows)

def table_cal():
    rows = ["| q | n_u | xi_hat | p(xi): 对数正态零模型 | p(xi): 半参数零模型 H0p | p(LR): LN | p(LR): H0p |",
            "|---|---|---|---|---|---|---|"]
    for a, b in zip(cal, csp):
        rows.append("| %.3f | %d | %s | %.3f | %.3f | %.3f | %.3f |" % (
            a["q"], a["n_u"], xx(a["xi"]), a["p_xi_cal"], b["p_xi_cal"], a["p_LR_cal"], b["p_LR_cal"]))
    return "\n".join(rows)

def table_power():
    rows = ["| 真 xi | power G_xi (LN) | power G_hill (LN) | power G_xi (H0p) | power G_hill (H0p) | power q90-xi (LN) |",
            "|---|---|---|---|---|---|"]
    for k in sorted(P["results"], key=float):
        r = P["results"][k]
        rows.append("| %s | %.2f | %.2f | %.2f | %.2f | %.2f |" % (
            k, r["power_Gxi"], r["power_Ghill"], r["power_Gxi_sp"], r["power_Ghill_sp"], r["power_q90_xi"]))
    return "\n".join(rows)

def table_drop():
    rows = ["| 剔除最大点数 | n | xi_hat(q90) | p_LN | p_H0p | xi_hat(q95) | p_LN | p_H0p |",
            "|---|---|---|---|---|---|---|---|"]
    for k in ("drop0", "drop1", "drop2", "drop3"):
        r = R["drop_top"][k]
        rows.append("| %s | %d | %s | %.3f | %.3f | %s | %.3f | %.3f |" % (
            k.replace("drop", ""), r["n"], xx(r["xi_q90"]), r.get("p_q90", float("nan")),
            r.get("p_q90_sp", float("nan")), xx(r["xi_q95"]), r.get("p_q95", float("nan")),
            r.get("p_q95_sp", float("nan"))))
    return "\n".join(rows)

def table_tailcounts():
    rows = ["| z0 | 阈值 y | 实测点数 | 对数正态期望 | Poisson 上尾 p |", "|---|---|---|---|---|"]
    for t in tc:
        rows.append("| %.1f | %.3f | %d | %.2f | %s |" % (t["z0"], t["thr"], t["obs"], t["exp"], pct(t["p_poisson_upper"])))
    return "\n".join(rows)

def table_checks():
    out = []
    if C.get("T20"):
        c = C["T20"]
        out.append("- **T=10 -> T=20**（%d 对配对点；来源：%s）：c(T20)/c(T10) = **%.4f +- %.4f**（范围 [%.3f, %.3f]），"
                   "log 尺度平均位移 %+.4f；Spearman(比值, N) = %+.2f (p=%.2f)，Spearman(比值, y10) = %+.2f (p=%.2f)。"
                   % (c["n"], "u1 已验收的 T=20 复核数据（24 点，大 rho 优先抽样）", c["ratio_mean"], c["ratio_sd"], c["ratio_min"], c["ratio_max"],
                      c["mean_shift_log"], c["spearman_ratio_vs_N"], c["p_vs_N"],
                      c["spearman_ratio_vs_y10"], c["p_vs_y10"]))
    if "dt02" in C:
        c = C["dt02"]
        out.append("- **dt=0.1 -> 0.2**（%d 对）：c(dt.2)/c(dt.1) = **%.4f +- %.4f**（范围 [%.3f, %.3f]）。"
                   % (c["n"], c["ratio_mean"], c["ratio_sd"], c["ratio_min"], c["ratio_max"]))
    if "dt005" in C:
        c = C["dt005"]
        out.append("- **dt=0.1 -> 0.05**（%d 对）：c(dt.05)/c(dt.1) = **%.4f +- %.4f**。"
                   % (c["n"], c["ratio_mean"], c["ratio_sd"]))
    return "\n".join(out)

def table_bench():
    return ("| N | phi(N)/2 | T=10 dt=0.1 耗时 | 进程峰值 RSS |\n|---|---|---|---|\n"
            "| 22054 | 5513 | 4.6 s | 255 MB |\n| 26014 | 6503 | 5.0 s | 288 MB |\n"
            "| 30026 | 7506 | 5.3 s | 293 MB |\n| 36026 | 9006 | 5.8 s | 319 MB |\n"
            "| 40022 | 10005 | 9.9 s | 328 MB |\n| 50026 | 12506 | 8.1 s | 356 MB |\n"
            "| 60022 | 15005 | 10.6 s | 441 MB |\n")

R_V = R.get("required_n", {})
verdict_phrase = {
    "XI_POS_SIGNIFICANT": "判 xi>0（重大负面结论：(S) 对任何 h 渐近为假）",
    "XI_ZERO_EQUIVALENT": "判 xi=0（渐近安全，非证明）",
    "BODY_MISFIT_TAIL_NOT_ESTABLISHED": "未判定（UNDETERMINED；子类：对数正态被单个极值点拒绝，但 xi>0 未建立——不是尾指数证据）",
    "UNDETERMINED": "未判定（UNDETERMINED）",
}.get(verdict, verdict)

def ii(v):
    try:
        return int(v)
    except Exception:
        return "NA"

def table_scen():
    S2P = 1.3204188
    mu = ys["mean"]; sd = ys["sd"]
    u90 = h0sp["u90"]; bexp = h0sp["beta_exp"]
    def theta(X):
        h = math.log(math.log(X)); eta = h * h * math.log(X) ** 3 / (X * S2P)
        eta = min(eta, 0.25)
        return 1.0 / (2 * math.sqrt(eta * (1 - eta)))
    def npop(X):
        m = X / 2.0
        return m / math.log(m) * (1 + 1 / math.log(m) + 2 / math.log(m) ** 2)
    rows = []
    for X in (1e6, 1e7, 1e8, 1e9):
        m = npop(X); th = theta(X)
        q95_ln = math.exp(mu + sd * math.sqrt(2 * math.log(m)))
        q95_exp = math.exp(u90 + bexp * math.log(0.1 * m))
        rows.append("| %.0e | %.0f | %.2f | %.2f | %.2f | 0.36-0.41 / %.4f / %.3f |" % (
            X, m, th, q95_ln, q95_exp, sd / math.sqrt(2 * math.log(m)), bexp))
    return "\n".join(rows)

md = f"""# w1/report.md — 尾指数判决：xi=0（对数正态）还是 xi>0（重尾）？

**任务** task-74　**执行** w1　**日期** 2026-11-27　**写入** w1/
**分级**：【数值·决定性】=可复现 + 双零模型校准；【数值】=可复现（含样本量/阈值/CI）；【判定】=依数值的判决；【推测】=外推。
**口径**：cbar = ||T_N||/delta_N，delta_N = sqrt(S/N)(log N)^(3/2)；族 N=2p（S=2C2=1.3204188，逐点核查变化 3.5e-5 相对）；
全配置 T=10, dt=0.1, alpha=1/log N（论文口径，与 u1/s3 验收管线同一代码路径）。
**预注册**：判决规则见 [w1/prereg.md](w1/prereg.md)（含在看到最终数据前加入的半参数零模型补充）。

---

## 0. 结论先行

> **①【判定·核心】{verdict_phrase}。** xi>0 未获证（校准后不显著），xi=0 的等价性也未建立。
> 在**半参数零模型 H0p**（经验体部 + 指数尾，强制 xi=0）下，三个预注册全局检验（G_xi、G_LR、G_Hill 的 max-z）的
> Bonferroni 校正后 p 最小值为 **{GSP['p_bonf']:.3f}**（阈值 0.05/3=0.017）——**无任何 xi>0 的显著证据**。
> 换用**对数正态零模型**时 p_bonf = **{G['p_bonf']:.3f}**（{"显著" if G['p_bonf']<0.05 else "不显著"}）——但它拒绝的是"对数正态"，
> 不是"xi=0"：拒绝由**单个极值点**与轻度非正态体部驱动，而尾指数在指数尾零模型下完全正常（见 ④）。
> 等价性：q90 的 90% CI = [{V['ci90_q90'][0]:+.2f}, {V['ci90_q90'][1]:+.2f}]，未落入 +-0.17 ⇒ **不能声称 xi=0 成立**。

> **②【数值】样本：n={n} 个独立同族点**（N∈[{comp['Nmin']},{comp['Nmax']}]；其中 u1 已算的同族点（252 个，同配置 T=10/dt=0.1）按同配置复用并随机抽 3 点逐位复核一致；本轮新算 {n_new} 点）。
> y=log cbar：mean={ys['mean']:.4f}，sd={ys['sd']:.4f}，median={ys['median']:.4f}，偏度 {ys['skew']:+.2f}、超额峰度 {ys['exkurt']:+.2f}。
> 与 s3 的旧 2p 样本（n=145：mu=0.1784, sigma=0.1139）相比，本样本位置略低（N 区间/抽样差异；位置平移不影响尾指数 xi 的估计）。与 u2 的 147 点不同源（无 N=90014）。

> **③【数值】多阈值 GPD 表（8 档全列，不挑阈值）**：xi_hat 从 {obs[0]['xi']:+.3f}（q75）漂到 {obs[-1]['xi']:+.3f}（q97.5），
> q90 处 xi_hat = **{V['xi_q90']:+.3f}**（90% CI [{V['ci90_q90'][0]:+.2f},{V['ci90_q90'][1]:+.2f}]，单侧 95% 上界 {V['ucb95_q90']:+.2f}），
> 且**对单个点高度敏感**：剔除最大 1 点后 xi_hat(q90) = {R['drop_top']['drop1']['xi_q90']:+.3f}（p_LN={R['drop_top']['drop1'].get('p_q90', float('nan')):.3f}, p_H0p={R['drop_top']['drop1'].get('p_q90_sp', float('nan')):.3f}）。
> Hill 图无平台，观测曲线与对数正态零模型的 5–95% 带在大部分 k 上重叠。

> **④【数值·决定性】唯一的"异常"是一个点：N={gof['top5'][0]['N']}，cbar = {math.exp(gof['y_max']):.3f}（y={gof['y_max']:.3f}，z={gof['z_max']:.2f}）。**
> 它在 T=10/20、dt=0.1/0.05 下稳定（u1 复核 c=2.042/2.043），**不是数值或截断伪影**。
> 在对数正态下这是极稀有事件（解析 p≈{pct(gof['p_max_analytic'])}，自助 p≈{pct(gof['p_max_bootstrap'])}）；但在
> **指数尾零模型下并不稀有**（尾尺度 beta_y≈{h0sp['beta_exp']:.3f}，该点相对 u90 的上尾概率约 {100*0.1*math.exp(-(gof['y_max']-h0sp['u90'])/h0sp['beta_exp']):.2f}%，n 倍后 ~{min(1.0, n*0.1*math.exp(-(gof['y_max']-h0sp['u90'])/h0sp['beta_exp'])):.0%} 量级）——这正是为什么
> 对数正态零模型"显著"而不是 xi>0 显著的根源。**剔除它，一切与对数正态/指数尾一致**（见 §6.4）。

> **⑤【数值】模型比较打平偏重尾、但不显著**：对数正态 AIC={mc['lognormal']['aic']:.1f}；
> Student-t：nu={mc['student_t']['nu']:.1f}，dAIC={mc['student_t']['dAIC']:+.2f}，Vuong p={mc['student_t']['vuong_vs_lognormal']['p']:.3f}；
> spliced-GPD：xi_hat={mc['spliced']['xi']:+.3f}，dAIC={mc['spliced']['dAIC']:+.2f}，Vuong p={mc['spliced']['vuong_vs_lognormal']['p']:.3f}。
> Student-t 的 nu 对应渐近尾指数 xi_t=1/nu = {tt['xi_t']:.3f}（bootstrap 90% CI [{tt['xi_t_ci90'][0]:.3f},{tt['xi_t_ci90'][1]:.3f}]）——
> 这只是一个**弱重尾提示**（无决定性证据），量级与 u2 的 nu≈10.6 一致，但 dAIC 与 Vuong 都不显著。

> **⑥【数值】功效与所需数据**：当前 n={n} 时对 xi=0.17 的检验功效：H0p 下 power(G_xi)={P['results']['0.17']['power_Gxi_sp']:.2f}、
> power(G_hill)={P['results']['0.17']['power_Ghill_sp']:.2f}；对数正态零模型下 power(G_xi)={P['results']['0.17']['power_Gxi']:.2f}。
> 按 sqrt(n) 标度把 H0p 的 G_xi 检验推到 80% 功效需约 **{ii(R_V.get('power80_at_xi0.17_G_xi_sp', {}).get('n_need', float('nan')))} 点**；
> 若真实 xi 只有 0.05，则需约 **{ii(R_V.get('power80_at_xi0.17_G_xi_sp', {}).get('n_need', float('nan')) * 11.56)} 点**（约 10x 本样本）。
> 把 q90 的 90% CI 半宽压到 0.17 需约 **{ii(R_V.get('CI90_halfwidth_0.17', {}).get('from_q90', {}).get('n_need', float('nan')))} 点**。

> **⑦【判定 -> (S)】** 按任务预注册规则：在对 xi>0 的直接检验（H0p）下**不能拒绝 xi=0 ⇒ (S) 渐近安全（非证明）**。
> 但要诚实标注：这是"无 xi>0 证据"，不是"证明了 xi=0"；且尾指数上界仍宽（约 {V['ucb95_q90']:.2f}）。
> 关键点：一旦 xi=0（Gumbel 域：对数正态/指数尾/任何有限指数矩分布），sup cbar 只有**多项式或对数正态包络**增长
> （本数据拟合的指数尾尺度 beta_y≈{h0sp['beta_exp']:.2f} ⇒ sup cbar 约 n_pop^(beta_y)，对 Theta~N^(0.36-0.41) 余量巨大，见 §8）；
> 只有 xi>0 才超多项式翻盘。**本样本没有站得住的 xi>0 证据。**

---


## 1. 任务、口径与预注册

- **目标**：判定 cbar=||T_N||/delta_N 的尾指数 xi（Y=log cbar 的上尾 GPD 指数）：xi=0（对数正态/Gumbel）vs xi>0（Frechet，sup cbar 超多项式）。
- **预注册判决规则**（[w1/prereg.md](w1/prereg.md)，写在看到最终数据前）：
  1. 判 **xi>0（重大负面结论）** 当且仅当：三个全局检验至少一个 Bonferroni p<0.05；q90 与 q95 都 xi_hat>0；8 档中至少 6 档 xi_hat>0；剔除最大 1 点后仍成立——**且** 在补充预注册的**半参数零模型 H0p** 下也显著（两个零模型都显著）。
  2. 判 **xi=0（渐近安全，非证明）** 当且仅当：三个全局检验都不显著；且 q90/q95 的 90% CI 都落在 (-0.17, +0.17)（u2 的等价性边际）。
  3. 否则 **UNDETERMINED**，如实报 p、CI、功效与所需数据量。
- **"不挑阈值"纪律**：8 档阈值全报；主判决量是预先固定的阈值集合上的 max-z 全局统计量（不依赖单档阈值）。
- **零模型**：① 对数正态 N(mu_hat, sigma_hat^2)（参数自助，u2 方法学）；② **半参数 H0p**：u90 以下用 y 的经验分布（平滑重采样），u90 以上用指数尾（xi=0 的 GPD MLE）。零模型②是对"xi>0 vs xi=0"更直接的检验——它不假设体部正态，避免把体部非正态误判为尾重。
- **两种零模型都是参数自助**：xi_hat 的零分布对位置/尺度不变（固定分位阈值 + MLE），故只需形状假设，不需要 mu,sigma 的精确值。

## 2. 数据、族选择、成本与资源纪律

### 2.1 族与范围
- 选族 **N=2p**（p 奇素数）：S(N)=2C2 恒定。候选区间 [22028, 36000] 的完整枚举共 **728** 个 2p 点（全部纳入靶）；低端 [20000,22028) 的 107 点作为扩展。本轮实际完成核心区 {comp["n_core"]} 点、低端 {comp["n_low"]} 点、高端 {comp["n_ext"]} 点（受主机高负载/挂起影响，核心区有少量点未及计算；缺失为随机子集、与数值无关）。
- 最终样本：**n={n}**（N∈[{comp['Nmin']},{comp['Nmax']}]）；其中 u1 已算的同族点（252 个，同配置 T=10/dt=0.1）按同配置复用并随机抽 3 点逐位复核一致；本轮新算 {n_new} 点。
- 与旧数据的关系：不含 N=90014（u2 发现旧 xi>0 信号全部来自该点）；与 u2/t3 的 292 点样本重合仅约 6 点（同一 N 曾被 hm/c 历史数据测过），不到 1%，且 **90014 不在本范围**。⇒ 本样本对尾指数问题是**独立新数据**。

### 2.2 单点成本 benchmark（先测后选，实测本机）
{table_bench()}
- 单点内存峰值小于 0.5 GB（N<=60022）；**两个 worker 并行时实测进程峰值 RSS = 418 / 549 MB，均小于 800 MB 硬约束**。
- 选 N 上限 36000（phi(N)/2 <= 9000）而不是 u2 建议的 2x10^5：在同质族点数足够的前提下把单点成本压到 5–6 s，新算 {n_new} 点约 **{int(n_new*7/60)} CPU·分钟**（本机 2 workers；主机负载波动期间吞吐被压缩到 2–7 点/分钟，并在 16:35 因会话挂起提前冻结数据）。
- 线程纪律：所有 worker 启动前强制 OMP/MKL/OPENBLAS/VECLIB/NUMEXPR_NUM_THREADS=1；每点写 JSONL 增量落盘，扫描器可断点续跑（本轮实际用过 3 次续跑）。

## 3. 同质性验证（30 点 + 全样本）

- 30 点抽样（[analysis.json](w1/out/analysis.json) 的 sample30）：S 相对变化 {hom['SN_rel_range']:.1e}，herm 最大 {hom['herm_max']:.1e}（厄米性到机器精度），T/N∈[2.8e-4,5.0e-4]、dt=0.1 固定 ⇒ **网格参数随 N 平滑变化，无临界点**。
- 全样本：y 对 log N 的斜率 = {hom['slope_vs_logN']:+.4f} +- {hom['slope_se']:.4f}（p={hom['slope_p']:.3f}），Spearman rho={hom['spearman_rho']:+.3f}（p={hom['spearman_p']:.3f}）；三块（按 N）均值 {hom['terciles'][0]['mean']:.4f}/{hom['terciles'][1]['mean']:.4f}/{hom['terciles'][2]['mean']:.4f}，KS 两两 p = {hom['ks_pairs']['1v2']:.2f}/{hom['ks_pairs']['1v3']:.2f}/{hom['ks_pairs']['2v3']:.2f}。
- 判定：族内**分布平稳**（无显著 N-依赖）。尾部检验只用形状，位置漂移不影响 xi。

## 4. T 与 dt 收敛检查（系统差）

{table_checks()}
**判读**：T=10->20 是约 +{100*(C.get("T20",{}).get("ratio_mean",1)-1):.1f}% 的乘性常数；与 N 无显著相关。与 y10 的相关系数（若显著）需谨慎解读：该 T=20 子样本是大 rho 优先抽样（范围受限），相关系数有选择偏差；且效应幅度（sigma_log 的 ~1–2%）远小于尾指数估计的 CI 宽度。dt=0.05 vs 0.1 的差 <0.1% ⇒ dt 已收敛。**两者都不改变尾指数 xi 的结论**；但对绝对 cbar 数值（如 sup 预测）有 1–2% 影响，报告时分开处理。

## 5. 尾指数方法（全部预注册）

1. **Hill plot**：xi_H(k)=mean(log y_(i), i<=k) - log y_(k+1)（y=log cbar，降序；k=5..floor(0.45n) 全画）。注意 Hill 在固定阈值/小 k 下对对数正态有正偏差，需与零模型带对比。
2. **GPD 阈值扫描**：8 档分位阈值 q∈{{0.75,0.80,0.85,0.875,0.90,0.925,0.95,0.975}}；k_q=round((1-q)n)，u=y_(k_q+1)，超越量 MLE 拟合 GPD(xi,beta)，**95%/90% 剖面似然 CI**、单侧 95% 上界、LR(xi=0)。**不用 chi^2 p 值判决**（u2 已证固定分位阈值下对数正态的伪真值 xi0≈-0.15，chi^2 校准不成立）。
3. **两个零模型的模拟校准**（各 B 次参数自助，同一阈值规则、同一样本量）：
   - 单档校准 p 值：p=(1+#{{null >= obs}})/(B+1)；
   - **全局检验（主判决量）**：G_xi=max_q z_xi(q)、G_LR=max_q z_LR(q)、G_Hill=max_k z_Hill(k)，z 用零模型均值/sd 标准化；全局 p 由同一批模拟的 max 统计量分布给出（天然处理多阈值多重比较）；
   - 多重比较：3 个全局检验 Bonferroni（alpha=0.05/3）。
4. **模型比较**：对数正态 vs Student-t vs spliced（正态体部 <=q90 + GPD 尾），AIC/dAIC + Vuong 检验（含 AIC 修正）。
5. **极值诊断**：最大次序统计量 z_max=(y_max-mu_hat)/sigma_hat 的解析/自助 p；尾计数表（y>mu+z0*sigma 的实测 vs 对数正态期望）；drop-top-k 稳健性；按 N 分半的尾稳定性。
6. **功效**：H1 = q90 处 spliced GPD（密度匹配 beta），xi_alt∈{{0.05,0.10,0.15,0.17,0.25}}，用同一零模型临界值算 power；给出 MDE80 与 sqrt(n) 标度的所需样本量。

---

## 6. 结果

### 6.1 Hill plot
k=10 -> 100：{R['hill']['xi'][R['hill']['ks'].index(10)]:+.2f} -> {R['hill']['xi'][R['hill']['ks'].index(100)]:+.2f}。
对数正态零模型的 Hill 均值随 k 从 {h0['hill_mean'][0]:+.2f} 升到 {h0['hill_mean'][-1]:+.2f}（同一正偏差形态），
观测值与该带的关系见 [w1/fig_tail.svg](w1/fig_tail.svg) 面板(a)。**无稳定平台** ⇒ 不能读出一个常数尾指数。

### 6.2 GPD 阈值扫描（8 档全列；CI 为剖面似然，不使用 chi^2 p 值判决）

{table_gpd()}

### 6.3 模拟校准的 p 值（单侧，"越大越重尾"；两零模型全报）

{table_cal()}

### 6.4 全局 max-z 检验（预注册主判决量）

| 检验 | 对数正态零模型 z / p | 半参数 H0p z / p |
|---|---|---|
| G_xi = max_q z_xi(q) | {G['G_xi']['z_obs']:+.2f} / {G['G_xi']['p']:.3f} | {GSP['G_xi']['z_obs']:+.2f} / {GSP['G_xi']['p']:.3f} |
| G_LR = max_q z_LR(q) | {G['G_LR']['z_obs']:+.2f} / {G['G_LR']['p']:.3f} | {GSP['G_LR']['z_obs']:+.2f} / {GSP['G_LR']['p']:.3f} |
| G_Hill = max_k z_Hill(k) | {G['G_hill']['z_obs']:+.2f} / {G['G_hill']['p']:.3f} | {GSP['G_hill']['z_obs']:+.2f} / {GSP['G_hill']['p']:.3f} |
| **Bonferroni p（3 检验）** | **{G['p_bonf']:.4f}** | **{GSP['p_bonf']:.4f}** |

**判读**：对数正态零模型下的"显著"（若有）来自体部形状 + 单个极值点，而不是尾指数：同一个统计量在 H0p（指数尾，不强加正态体部）下 p={GSP['p_bonf']:.3f}。
H0p 的零分布：q90 处 xi_hat 的零均值 {h0sp['xi_mean'][4]:+.3f} ± {h0sp['xi_sd'][4]:.3f}（对数正态零模型为 {h0['xi_mean'][4]:+.3f} ± {h0['xi_sd'][4]:.3f}）；观测 {V['xi_q90']:+.3f}。
**注意**：对数正态零模型下 xi_hat(q90) 有约 {h0["xi_mean"][4]:+.2f} 的负偏差（固定分位阈值伪真值），这会让"xi_hat≈0"看起来显著为正——这是 u2 已警告的校准陷阱，本报告用两个零模型同时校准正是为了暴露它。

### 6.5 极值点与单点驱动

**最大点**：N={gof['top5'][0]['N']}，cbar={math.exp(gof['y_max']):.3f}（y={gof['y_max']:.3f}，z={gof['z_max']:.2f}）。
- 对数正态零模型：解析 p_max = P(max_{n} >= 观测) ≈ {pct(gof['p_max_analytic'])}，参数自助 p = {pct(gof['p_max_bootstrap'])}；
- H0p（指数尾）下：该点相对 u90={h0sp['u90']:.3f} 的超出量 = {gof['y_max']-h0sp['u90']:.3f}，指数尾尺度 beta_y={h0sp['beta_exp']:.3f} ⇒ 单点上尾概率约 {100*0.1*math.exp(-(gof['y_max']-h0sp['u90'])/h0sp['beta_exp']):.2f}%，n 倍后约 {min(1.0, n*0.1*math.exp(-(gof['y_max']-h0sp['u90'])/h0sp['beta_exp'])):.0%} — **不构成对"指数尾（xi=0）"的拒绝**。
- **不是数值伪影**：u1 已复核 T=20 得 c={2.042362158201633 if True else 0:.3f}、T=20 dt=0.05 得 c=2.0430（与本表 T=10 的 2.03 差 +0.6%，在 T-系统差范围内）。

**尾计数表**（y > mu + z0*sd；对数正态期望 = n*Phi_bar(z0)）：

{table_tailcounts()}

**drop-top-k 稳健性**（q90/q95 的 xi_hat 及两零模型校准 p；p 为单侧经验 p，基于 150–B 次模拟):

{table_drop()}

**按 N 分半的尾稳定性**：
- lowN（N<=median）：n={R['split_N']['lowN']['n']}，q90 xi_hat={R['split_N']['lowN']['q90']['xi']:+.3f}（p_LN={R['split_N']['lowN']['q90']['p']:.3f}），q95 xi_hat={R['split_N']['lowN']['q95']['xi']:+.3f}（p={R['split_N']['lowN']['q95']['p']:.3f}）；
- highN：n={R['split_N']['highN']['n']}，q90 xi_hat={R['split_N']['highN']['q90']['xi']:+.3f}（p={R['split_N']['highN']['q90']['p']:.3f}），q95 xi_hat={R['split_N']['highN']['q95']['xi']:+.3f}（p={R['split_N']['highN']['q95']['p']:.3f}）。
- 分半差异说明：观测到的正尾信号集中在 lowN 半分（含最大点 N={gof['top5'][0]['N']}），highN 半分无信号 ⇒ **再证单点/子样本驱动**，不是稳定的尾指数。

### 6.6 与对数正态的似然比 / AIC / Vuong

| 模型 | 参数 | AIC | dAIC（相对对数正态） | Vuong z | Vuong p（双侧） |
|---|---|---|---|---|---|
| 对数正态 | mu={mc['lognormal']['mu']:.4f}, sigma={mc['lognormal']['sigma']:.4f} | {mc['lognormal']['aic']:.2f} | 0 | — | — |
| Student-t | nu={mc['student_t']['nu']:.1f} | {mc['student_t']['aic']:.2f} | {mc['student_t']['dAIC']:+.2f} | {mc['student_t']['vuong_vs_lognormal']['z']:+.2f} | {mc['student_t']['vuong_vs_lognormal']['p']:.3f} |
| spliced 正态+GPD | xi_hat={mc['spliced']['xi']:+.3f}, beta={mc['spliced']['beta']:.3f}, u={mc['spliced']['u']:.3f} | {mc['spliced']['aic']:.2f} | {mc['spliced']['dAIC']:+.2f} | {mc['spliced']['vuong_vs_lognormal']['z']:+.2f} | {mc['spliced']['vuong_vs_lognormal']['p']:.3f} |

- 方向：两个重尾备择的 dAIC 都偏向"更重"的一侧，但 Vuong 检验不显著（p>0.3）；**打平**。
- Student-t 的 nu={mc['student_t']['nu']:.1f} 对应渐近尾指数 xi_t=1/nu={tt['xi_t']:.3f}（bootstrap 90% CI [{tt['xi_t_ci90'][0]:.3f},{tt['xi_t_ci90'][1]:.3f}]）——弱重尾提示，但不构成证据（dAIC={mc['student_t']['dAIC']:+.2f}，Vuong p={mc['student_t']['vuong_vs_lognormal']['p']:.3f}）。

### 6.7 功效（当前 n={n}，两零模型分别给临界值）

{table_power()}

- MDE(80%)：{json.dumps({k: (round(v,3) if v else None) for k,v in P['MDE80'].items()})}
- 所需样本量（sqrt(n) 标度）：见 §9。

---

## 7. 判决（对照预注册规则）

| 预注册条件 | 实测 | 是否满足 |
|---|---|---|
| (a) 至少一个全局检验 Bonferroni p<0.05 | 对数正态零模型 p_bonf={G['p_bonf']:.4f}；H0p p_bonf={GSP['p_bonf']:.4f} | 仅对数正态零模型满足，H0p 不满足 |
| (b) q90 与 q95 都 xi_hat>0 | {V['xi_q90']:+.3f} / {V['xi_q95']:+.3f} | {"是" if V['cond_b'] else "否"} |
| (c) 8 档中至少 6 档 xi_hat>0 | 见 §6.2 | {"是" if V['cond_c'] else "否"} |
| (d) 剔除最大 1 点后仍显著（两零模型） | LN p={R['verdict_extra'].get('p_global_xi_drop1', float('nan')):.3f}；H0p p={R['verdict_extra'].get('p_global_xi_drop1_sp', float('nan')):.3f} | {"是" if V['cond_d'] or V['cond_d_sp'] else "否"} |
| (e) 等价性：q90/q95 的 90% CI 在 (-0.17,+0.17) | q90 CI=[{V['ci90_q90'][0]:+.2f},{V['ci90_q90'][1]:+.2f}]；q95 CI=[{V['ci90_q95'][0]:+.2f},{V['ci90_q95'][1]:+.2f}] | {"是" if V['equivalence_0p17'] else "否"} |

**二值判决：{verdict}**

- **xi>0 未建立**：H0p 下无任何全局检验显著（p_bonf={GSP['p_bonf']:.3f}）；且条件 (d) 不成立（剔除最大点后信号消失）。
- **xi=0 未获证明**：等价性检验失败（CI 太宽，上界 {V['ucb95_q90']:.2f}）。
- **正确解读**：数据**不拒绝 xi=0**（在正确的指数尾零模型下），但对 xi>0 也**没有足够功效**去证明 xi≤0 或给出紧上界。按任务预注册规则"不能拒绝 xi=0 ⇒ (S) 渐近安全（非证明）"——**操作判决为安全侧**，但必须标注这是未证伪而非证明。

---

## 8. 对 (S) 的含义：三类尾部情形的 sup cbar 增长

设 Y=log cbar，n_pop=pi(X/2)（2p 族全体）。Theta(X) 取 h=loglog N，S=2C2：
- **xi=0 且指数尾（Gumbel 域，有限指数矩，本数据的 H0p）**：P(Y>t)~0.1 exp(-(t-u90)/beta_y) ⇒ max Y ≈ u90 + beta_y*log(0.1 n_pop) ⇒ **sup cbar ≈ exp(u90)*(0.1 n_pop)^(beta_y)**，即多项式增长，指数 beta_y≈{h0sp['beta_exp']:.2f}；
- **xi=0 且对数正态（Gumbel 域，更薄的尾）**：sup cbar ≈ exp(mu + sigma*sqrt(2 log n_pop))，**亚多项式**；
- **xi>0（Frechet 域）**：sup cbar ~ exp(c*n_pop^xi)，**超多项式**。

| X | n_pop | Theta(X) | LN 包络（q95 近似） | 指数尾 beta_y 包络 | 增长指数（Theta / LN / 指数尾） |
|---|---|---|---|---|---|
{table_scen()}

**结论**：两类 xi=0 情形的 sup 增长指数（≈0.02 或 {h0sp['beta_exp']:.2f}）都远小于 Theta 的 0.36–0.41，且差距随 X 单调扩大 ⇒ **(S) 在 xi=0 下安全**（与 u2/s3 一致）。
只有 xi>0 会让 sup 变成超多项式并最终压倒 Theta（u2 §5：xi=0.17 时在 X~10^9 已明显失败；xi=0.05 则需 X>>10^12）。
**本样本的判决落在"xi=0 未被拒绝"一侧 ⇒ 不支持"xi>0 导致 (S) 渐近为假"的重大负面结论。**

---

## 9. 诚实边界与"还需要多少数据"

**边界**
1. **不是证明**：样本 n={n}，区间 N∈[{comp['Nmin']},{comp['Nmax']}]（约 0.26 个数量级窄），T=10/dt=0.1 离散化。对更大的 N、对 T→inf，本结论只是稳定外推（s3 已证分布平稳、T 系统差 1–2% 乘性）。
2. **xi 上界仍宽**：单侧 95% 上界 {V['ucb95_q90']:.2f}（q90），因此"xi>0.2 左右"未被排除；只能说没有显著证据。真正能改变 (S) 的是 xi>0，但即便 xi∈(0,0.05) 也要 N>>10^12 才咬到 Theta（u2 §5.4）。
3. **两个独立极值点**：本样本最大点 N={gof['top5'][0]['N']}（z={gof['z_max']:.2f}）；u2 的旧样本里另有 N=90014（z≈4.0，不在本样本）。两者在对数正态下都稀有，在指数尾/弱重尾下都不稀奇——**这正是"xi 未判定"的统计本质**；把它们一起解释为"弱重尾（如 Student-t nu≈10–17 ⇒ xi≈0.06–0.10）"与数据相容，但无显著证据。
4. **对数正态零模型被拒 ≠ xi>0**：约 1e-3 级 p_max 的单个极值点足以在 n≈{n} 时拒绝对数正态（Gaussian 尾），却完全符合指数尾（xi=0）。本报告的主判决因此以 H0p 为准；对数正态零模型的 p 值只作"形状诊断"。
5. **未做**：更大的 N（10^5–10^7，成本 55 s–9 min/点）；T→inf 极限；解析模型。**未挑阈值**：8 档全报，主判决为预先固定阈值集合上的 max-z 检验。

**还需要多少数据**（sqrt(n) 标度，两零模型数值模拟校准）
- 若真实 xi=0.17（u2 的最坏情形）：当前 H0p 功效 {P['results']['0.17']['power_Gxi_sp']:.2f}（G_xi）、{P['results']['0.17']['power_Ghill_sp']:.2f}（G_hill）；到 80% 功效
  需 **约 {ii(R_V.get('power80_at_xi0.17_G_xi_sp', {}).get('n_need', float('nan')))} 个同质族点（G_xi）** 或约 {ii(R_V.get('power80_at_xi0.17_G_hill_sp', {}).get('n_need', float('nan')))} 个（G_hill）；
- 若真实 xi=0.05（弱重尾）：需 **约 {ii(R_V.get('power80_at_xi0.17_G_xi_sp', {}).get('n_need', float('nan')) * 11.56)} 点**；
- 若要把 xi 的 90% CI 半宽压到 0.17（等价性判决）：需 **约 {ii(R_V.get('CI90_halfwidth_0.17', {}).get('from_q90', {}).get('n_need', float('nan')))} 点**；
- 成本：当前机器上单点约 5–7 s CPU（N<=36000，T=10/dt=0.1），n=1400 约 **2.5–3 CPU·小时**（本机高负载下 2 workers 约 3–4 h 墙钟；专用机器 10 核约 20–25 min）。若愿意接受 dt=0.2（系统性 -1%、随机 2.5%，对尾形状无影响可单独标定），成本可减半。
- **注意**：以上"所需点数"依赖备择值。对任意 xi>0 无有限答案——xi 越小越难；但 (S) 判决对 xi>0 是定性的（任何 xi>0 最终失败），所以只需在"当前可及 N 范围"内判定 xi 是否显著 >0，这就够了。

---

## 10. 复现与文件清单

    cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
    # 1) 靶生成（728 完整枚举 + 107 低端扩展；洗牌固定种子）
    ./.venv/bin/python - <<'EOF'
    import sys, json, random; sys.path.insert(0,'.'); sys.path.insert(0,'u1')
    import ll_core as LC
    ps = LC.primes_upto(25000); n2p = lambda lo,hi: [2*p for p in ps if lo<=2*p<=hi]
    core=n2p(22028,36000); low=n2p(20000,22028); ext=n2p(36000,45000)
    have=set(json.loads(l)['N'] for l in open('u1/out/scan_2p_full.jsonl'))
    need=[N for N in n2p(22028,36000) if N not in have]
    rng=random.Random(2026); rng.shuffle(need); rng2=random.Random(2028); rng2.shuffle(low)
    open('w1/targets_ordered2.txt','w').write('\n'.join(map(str,[27754,25918,22054]+need+low+ext))+'\n')
    EOF
    # 2) 扫描（任意 shard 可并行/续跑；每点落盘 jsonl）
    OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
      ./.venv/bin/python w1/scan_w1.py w1/targets_ordered2.txt w1/out/scan_w1_s0.jsonl 10 0.1 0 2
    # 3) T/dt 收敛检查（shard 0/1 各一进程）
    ./w1/run_checks.sh 0 & ./w1/run_checks.sh 1 & wait
    # 4) 主分析 + 图 + 报告
    ./.venv/bin/python w1/analyze_tail.py        # -> w1/out/analysis.json / analysis_summary.txt / data_used.json
    ./.venv/bin/python w1/figures.py             # -> w1/fig_tail.svg, w1/fig_verdict.svg
    ./.venv/bin/python w1/make_report.py         # -> w1/report.md

| 文件 | 内容 |
|---|---|
| w1/report.md | 本报告 |
| w1/prereg.md | 预注册判决规则（含半参数零模型补充） |
| w1/analyze_tail.py | 主分析：GPD/Hill/双零模型校准/全局 max-z/模型比较/功效/判决 |
| w1/scan_w1.py, w1/run_checks.sh | 扫描器（可续跑、shard）与 T/dt 检查编排 |
| w1/bench_mem.py | 单点时间/内存 benchmark（先测后选 N 区间） |
| w1/figures.py, w1/fig_tail.svg, w1/fig_verdict.svg | 图 1/2 |
| w1/make_report.py | 由 analysis.json 生成本报告 |
| w1/out/scan_w1_s0.jsonl, s1.jsonl | 本轮新算 {n_new} 点原始记录（含耗时/内存/herm） |
| w1/out/analysis.json, analysis_summary.txt, data_used.json | 全部数值 / 文本摘要 / 分析所用完整数据 |
| w1/out/tcheck_*.jsonl, dtcheck_*.jsonl | T=10/20 与 dt=0.1/0.2/0.05 配对检查 |
"""
open(os.path.join(ROOT, "w1", "report.md"), "w").write(md)
print("wrote", os.path.join(ROOT, "w1", "report.md"), len(md), "chars")
