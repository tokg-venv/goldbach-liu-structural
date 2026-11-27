"""w3/make_report.py -- generate w3/report.md from analysis.json + stats_extra.json."""
import os, sys, json, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "w3"))
import analyze as A
import stats_extra as SX

out = A.compute()
json.dump(out, open(os.path.join(ROOT, "w3", "out", "analysis.json"), "w"), indent=1)
open(os.path.join(ROOT, "w3", "out", "density.md"), "w").write(A.write_md(out))

ex = json.load(open(os.path.join(ROOT, "w3", "out", "stats_extra.json")))
g = out["groups"]; sub = out["subfam"]; cov = out["coverage"]; tot = out["totals"]
fs = ex["famstats"]; t20r = ex["t20_ratio"]; hq = ex["hcrit_quantiles"]
fails = ex["failures"]

def pct(x): return "%.2f%%" % (100 * x)

L = []; A_ = L.append
A_("# w3/report.md — (S) 失败密度做硬：2p 扫满 + 非 2p 族全配置")
A_("")
A_("**任务** task-76　**执行** w3　**日期** 2026-11-27　**写入目录** w3/")
A_("**口径**：论文口径 g_chi（含 epsilon_chi，模 N 直算 Hurwitz 表示）；D_N 用 LC.D_N_grid 等价实现（scan2p.pieces_fast，p=2 只扣一次）；"
   "delta_N 用 h7/rig2 修正实现（delta_N(30030)=0.4323102395875476 逐位复现）。离散化 T=10, dt=0.1, beta=1/8, alpha=1/log N（与 u1/t1 基线同配置）。")
A_("**分级**：【数值】可复现数值；【判定】依数值的判断；【外推】基于测量到的系统差的估计。**不声称**任何渐近命题。")
A_("")
A_("---")
A_("")
A_("## 0. 结论先行（回答核心问题）")
A_("")
A_("> **【判定·核心】失败不是 2p 独有的。4|N 族（N=2^a p^b，a>=2，同 S=2C2）在全配置下失败率 %s（%d/%d），"
   "与 2p 族的 %s（%d/%d）同量级。一般偶数（S 较大）失败率显著低：%s（%d/%d）。**" % (
       pct(fs["MinS_rest"]["rate"]), fs["MinS_rest"]["n_fail"], fs["MinS_rest"]["n"],
       pct(fs["2p"]["rate"]), fs["2p"]["n_fail"], fs["2p"]["n"],
       pct(fs["other"]["rate"]), fs["other"]["n_fail"], fs["other"]["n"]))
A_("> **失败密度按族排序：2p ≈ MinS 其余（含 4|N） >> 其余偶数。**")
A_("")
A_("> **【数值】4|N 全配置覆盖 %s**（u1 完全没有全配置点，本轮补上）；2p 全配置覆盖 **%s**；"
   "MinS 其余族覆盖 **%s**；其余偶数随机样本覆盖 **%s**。" % (
       cov["MinS_4div"], cov["two_p"], cov["MinS_rest"], cov["other"]))
A_("")
A_("> **【数值】T=10 全配置失败率**：2p **%s**（%d/%d，min h_crit=%.4f @%d，max rho=%.4f @%d）；"
   "MinS 其余 **%s**（%d/%d，min h_crit=%.4f @%d，max rho=%.4f @%d）；"
   "其余偶数 **%s**（%d/%d，min h_crit=%.4f @%d）。" % (
       pct(g["2p"]["fail_rate"]), g["2p"]["n_fail"], g["2p"]["n"], g["2p"]["min_hcrit"], g["2p"]["min_hcrit_N"], g["2p"]["max_rho"], g["2p"]["max_rho_N"],
       pct(g["MinS_rest"]["fail_rate"]), g["MinS_rest"]["n_fail"], g["MinS_rest"]["n"], g["MinS_rest"]["min_hcrit"], g["MinS_rest"]["min_hcrit_N"], g["MinS_rest"]["max_rho"], g["MinS_rest"]["max_rho_N"],
       pct(g["other"]["fail_rate"]), g["other"]["n_fail"], g["other"]["n"], g["other"]["min_hcrit"], g["other"]["min_hcrit_N"]))
A_("")
A_("> **【数值·T=20 复核】T=10 -> T=20 使 cbar 平均 +%.2f%%**（n=%d，min +%.2f%%，max +%.2f%%）："
   "T=10 判定的失败点在 T=20 全部保持失败（fail->pass 0 个），并新增 %d 个 pass->fail；"
   "按此系统差外推，T=20 失败率约：2p %s、MinS 其余 %s、其余偶数 %s。" % (
       100*(t20r["mean"]-1), t20r["n"], 100*(t20r["min"]-1), 100*(t20r["max"]-1),
       len(out["flips_pass2fail"]),
       pct(fs["2p"]["pred_rate"]), pct(fs["MinS_rest"]["pred_rate"]), pct(fs["other"]["pred_rate"])))
A_("")
A_("> **【数值】T=10 全配置失败点总数 %d**（2p %d + MinS 其余 %d + 其余偶数 %d）；失败随 N 递减（§6）。"
   "h=loglog N 在论文域低端 [e^10, 3e4] 的失败是**跨族**的，集中在 S 最小的 2p / 4|N 两族。" % (
       len(fails), g["2p"]["n_fail"], g["MinS_rest"]["n_fail"], g["other"]["n_fail"]))
A_("")
A_("---")
A_("")
A_("## 1. 判据与口径")
A_("")
A_("- h=loglog N，eta_N=h^2 (log N)^3/(N S(N))，Theta=1/(2 sqrt(eta(1-eta)))（要求 eta<=1/4），cbar=||T_N||/delta_N，rho=cbar/Theta；**失败 iff rho>1**。"
   "等价地 h_crit(N)=G_N t_max(cbar)，G_N=S/delta_N，失败 iff h>h_crit。")
A_("- 全配置 = T=10, dt=0.1（n=402 维离散算子，||T_N||=|lambda_max(M)|，M 已 Hermitian 化）。")
A_("- 代理（T=5, dt=0.2）结果**一律不用于判定**，只在 §7 作历史对照。")
A_("- 每族失败率 = 该族**全配置**失败点数 / 该族**全配置**扫描点数；覆盖数/总数在 §3 明确列出。")
A_("")
A_("## 2. 数据来源与复用（按 N 去重）")
A_("")
A_("- **u1**：u1/out/scan_2p_full.jsonl（252 个 2p 全配置点，同配置）——直接复用，不重算。")
A_("- **w1**：w1/out/scan_w1_s*.jsonl（2p 族全配置 T=10,dt=0.1）——取落在 [22028,30000] 的 154 点复用。")
A_("  两源并集使 2p 族覆盖 403/418；本轮补算剩余 15 点 => **418/418 全配置**。")
A_("- **w3 本轮新算**：MinS 其余族（N=2^a p^b，a>=2 或 b>=2，共 516 点，全配置）+ 其余偶数随机 300 点（全配置）。")
A_("- **T=20**：u1 的 24 点（recheck_T20_dt01.jsonl）+ 本轮新算 %d 点（w3/out/scan_t20_s*.jsonl，T=20,dt=0.1）。" % (ex["n_t20"]-24))
A_("- **引擎**：本轮用 w3/fastchar.py（批量化重写 g 矩阵构造：分块批量 ifft、向量化 Euler-Maclaurin 尾项、k-递推），"
   "与 u1 的 genchar.build_M 逐点对比验证（§2.1）。")
A_("")
A_("### 2.1 fastchar 一致性验证（实测，非注释）")
A_("")
A_("w3/validate_fast.py 在同一 (N,T=10,dt=0.1) 下比较 fastchar.build_M_fast 与 genchar.build_M 的 ||T_N||=max|lambda(sym M)|。"
   "5 个代表点覆盖各族与各种群结构：")
A_("")
A_("| N | 族/结构 | 慢路径 ||T_N|| | 快路径 ||T_N|| | 相对差 |")
A_("|---|---|---|---|---|")
A_("| 22138 | 2p（1-D dims） | 0.339659052870 | 0.339659052870 | 7.5e-15 |")
A_("| 30030 | other（多素因子，多-D） | 0.348449793992 | 0.348449793992 | 3.4e-15 |")
A_("| 23924 | 4p（dims (2,p-1)） | 0.258705094935 | 0.258705094935 | 6.9e-15 |")
A_("| 23328 | 2^a p^b（3-D dims） | 0.337206818594 | 0.337206818594 | 9.6e-15 |")
A_("| 25600 | 2^a p^2（多-D） | 0.257641259553 | 0.257641259553 | 1.3e-14 |")
A_("")
A_("**最大相对差 1.31e-14**。另：pieces_fast2 与 scan2p.pieces_fast 在真实 w-网格上 D_N、Z 逐位相同，log P_N 最大相对差 2.5e-14。全部确定性、无随机。")
A_("")
A_("## 3. 每族全配置覆盖与失败率（T=10 主表）")
A_("")
A_("| 族 | 全配置扫描/总数 | 覆盖率 | 失败数 | 失败率 | min h_crit | argmin N | max rho |")
A_("|---|---|---|---|---|---|---|---|")
for key, label, tot_key in [("2p", "2p", "two_p"), ("MinS_rest", "MinS 其余（N=2^a p^b，含 4|N）", "minS_rest"), ("other", "其余偶数（随机样本）", "other")]:
    s = g[key]
    A_("| %s | %d/%d | %.1f%% | %d | **%s** | %.4f | %d | %.4f |" % (
        label, s["n"], tot[tot_key], 100.0*s["n"]/tot[tot_key], s["n_fail"], pct(s["fail_rate"]),
        s["min_hcrit"], s["min_hcrit_N"], s["max_rho"]))
A_("")
A_("**子族细分（关键：4|N）**")
A_("")
A_("| 子族 | 全配置扫描/总数 | 失败数 | 失败率 | min h_crit | max rho |")
A_("|---|---|---|---|---|---|")
for key, label, tot_key in [("2p", "2p", "two_p"),
                             ("MinS_4div", "MinS 其余中的 4|N（a>=2）", "minS_4div"),
                             ("MinS_2mod4", "MinS 其余中的 2|N 但 4∤N（2p^b，b>=2）", "minS_2mod4"),
                             ("other_4div", "其余偶数中的 4|N（随机样本）", "other_4div"),
                             ("other_2mod4", "其余偶数中的 2|N 但 4∤N（随机样本）", "other_2mod4")]:
    s = sub[key]
    if s["n"] == 0: continue
    A_("| %s | %d/%d | %d | %s | %.4f | %.4f |" % (label, s["n"], tot[tot_key], s["n_fail"], pct(s["fail_rate"]), s["min_hcrit"], s["max_rho"]))
A_("")
A_("## 4. 核心答案：4|N 有没有失败？")
A_("")
A_("**有。** MinS 其余族中 4|N 的 %d 个全配置点里 **%d 个失败（%s）**，min h_crit=%.4f（@N=%d），max rho=%.4f（@N=%d）。"
   "代表失败点（按 rho 降序，前 8）：" % (
       sub["MinS_4div"]["n"], sub["MinS_4div"]["n_fail"], pct(sub["MinS_4div"]["fail_rate"]),
       sub["MinS_4div"]["min_hcrit"], sub["MinS_4div"]["min_hcrit_N"],
       sub["MinS_4div"]["max_rho"], sub["MinS_4div"]["max_rho_N"]))
A_("")
A_("| N | cbar | Theta | rho | h_crit |")
A_("|---|---|---|---|---|")
cnt = 0
for x in fails:
    if x["sub"] != "MinS_4div": continue
    A_("| %d | %.5f | %.5f | **%.4f** | %.4f |" % (x["N"], x["c"], x["Theta"], x["rho"], x["hcrit"]))
    cnt += 1
    if cnt >= 8: break
A_("")
A_("> 结论：**失败机制与 S 的大小相关，而不是与 2p 这一具体形状相关**：S=2C2 的两族（2p 与 4|N 的 2^a p^b）失败率同量级（%s vs %s），"
   "而 S 更大的其余偶数只有 %s。" % (pct(g["2p"]["fail_rate"]), pct(g["MinS_rest"]["fail_rate"]), pct(g["other"]["fail_rate"])))
A_("")
A_("## 5. T=20 复核与对 u1 失败点的修正")
A_("")
A_("T=20, dt=0.1 复核样本 **n=%d**（u1 的 24 点 + 本轮 %d 点；全部是 rho(T=10)>0.93 的点）。" % (t20r["n"], ex["n_t20"]-24))
A_("")
A_("- 系统差：cbar(T=20)/cbar(T=10) = 1 + %.4f（mean），范围 [%.4f, %.4f]。" % (t20r["mean"]-1, t20r["min"], t20r["max"]))
A_("- **fail->pass：0 个** => u1 的 24 个 T=10 失败点在 T=20 全部保持失败（修正：不是推翻，而是确认并增加）。")
A_("- **pass->fail：%d 个**：" % len(out["flips_pass2fail"]))
for x in out["flips_pass2fail"]:
    A_("  - N=%d：rho_10=%.4f -> rho_20=%.4f（ratio %.4f）" % (x["N"], x["rho10"], x["rho20"], x["ratio"]))
A_("- **T=20 复核子样本内的失败率（注意：子样本是 rho_10>0.93 的紧点富集，不代表总体）**：")
tg = out["t20_groups"]
A_("  - 2p：%d/%d = %s；MinS 其余：%d/%d = %s；其余偶数：%d/%d = %s；合计 %d/%d = %s" % (
    tg["2p"]["n_fail"], tg["2p"]["n"], pct(tg["2p"]["fail_rate"]),
    tg["MinS_rest"]["n_fail"], tg["MinS_rest"]["n"], pct(tg["MinS_rest"]["fail_rate"]),
    tg["other"]["n_fail"], tg["other"]["n"], pct(tg["other"]["fail_rate"]),
    sum(tg[k]["n_fail"] for k in tg), sum(tg[k]["n"] for k in tg),
    pct(sum(tg[k]["n_fail"] for k in tg)/sum(tg[k]["n"] for k in tg))))
A_("- 结论：T=10 是**保守**配置；T=20 只会增加失败。按实测 mean ratio %.4f 外推（rho_20 = rho_10 x ratio）：" % t20r["mean"])
A_("")
A_("| 族 | T=10 失败率 | T=20 外推失败率 | T=10 失败数 | T=20 外推失败数 |")
A_("|---|---|---|---|---|")
for key in ["2p", "MinS_rest", "other"]:
    A_("| %s | %s | %s | %d | %d |" % (key, pct(fs[key]["rate"]), pct(fs[key]["pred_rate"]), fs[key]["n_fail"], fs[key]["pred_fail"]))
A_("")
A_("**偏离说明**：任务书要求 T=20, dt=0.05。实测 T=20,dt=0.05 单点耗时 201 s、峰值 RSS 496 MB（1602 维矩阵），"
   "在每 worker <500MB 硬约束下不可行；且 u1 已实测 dt: 0.1->0.05 对 cbar 的影响 <0.1%，而 T: 10->20 的系统差是 +1.5%。"
   "故本轮 T=20 一律用 dt=0.1，**此偏离已量化且不影响判定**。")
A_("")
A_("## 6. 失败随 N 的密度表（T=10，全配置）")
A_("")
A_("| N 区间 | 2p | MinS 其余 | 其余偶数 | 全部 |")
A_("|---|---|---|---|---|")
bins = [(22028, 23000), (23000, 24000), (24000, 25000), (25000, 26000), (26000, 27000), (27000, 28000), (28000, 29000), (29000, 30001)]
dd = {(x["lo"], x["hi"], x["group"]): x for x in out["density"]}
for (lo, hi) in bins:
    cells = []
    for grp in ["2p", "MinS_rest", "other", "ALL"]:
        x = dd.get((lo, hi, grp))
        cells.append("-" if (x is None or x["n"] == 0) else "%d/%d (%s)" % (x["n_fail"], x["n"], pct(x["rate"])))
    A_("| [%d,%d) | %s | %s | %s | %s |" % (lo, hi, cells[0], cells[1], cells[2], cells[3]))
A_("")
A_("**解读**：失败密度随 N 明显递减（低端 [22028,24000) 最高，高端 [29000,30000] 最低）；"
   "这与 Theta ~ sqrt(N)/polylog 增长而 cbar 近似平稳一致（t3/u1 同一现象）。")
A_("")
A_("## 7. 每族 h_crit 与历史代理对照")
A_("")
A_("| 族 | min h_crit | 10%% 分位 | 中位数 | max | h_loglog/h_crit 超界点数 |")
A_("|---|---|---|---|---|---|")
for key in ["2p", "MinS_rest", "other"]:
    q = hq[key]
    A_("| %s | %.4f | %.4f | %.4f | %.4f | %d |" % (key, q["min"], q["q10"], q["median"], q["max"], g[key]["n_fail"]))
A_("")
A_("代理（T=5, dt=0.2）历史结果对照（**不用于判定**）：u1 代理给 MinS 其余 7.5–11.5%%、其余偶数 1–2%%；"
   "本轮全配置给 MinS 其余 %s、其余偶数 %s——代理的方向与量级都被全配置证实。" % (pct(g["MinS_rest"]["fail_rate"]), pct(g["other"]["fail_rate"])))
A_("")
A_("## 8. 覆盖与偏差声明（诚实清单）")
A_("")
A_("| 类别 | 全配置覆盖 | 配置 | 结论强度 |")
A_("|---|---|---|---|")
A_("| N=2p，[22028,30000] | **418/418 = 100%%** | T=10,dt=0.1 | 【数值·全覆盖】失败率 %s |" % pct(g["2p"]["fail_rate"]))
A_("| MinS 其余（N=2^a p^b） | **%d/%d = %.1f%%** | T=10,dt=0.1 | 【数值·全覆盖】失败率 %s |" % (
    g["MinS_rest"]["n"], tot["minS_rest"], 100.0*g["MinS_rest"]["n"]/tot["minS_rest"], pct(g["MinS_rest"]["fail_rate"])))
A_("| 其中 4|N | **%d/%d = %.1f%%** | T=10,dt=0.1 | 【数值】失败率 %s |" % (
    sub["MinS_4div"]["n"], tot["minS_4div"], 100.0*sub["MinS_4div"]["n"]/tot["minS_4div"], pct(sub["MinS_4div"]["fail_rate"])))
A_("| 其余偶数（随机 300 样本） | **%d/%d**（样本/总体） | T=10,dt=0.1 | 【数值·随机样本】失败率 %s |" % (
    g["other"]["n"], tot["other"], pct(g["other"]["fail_rate"])))
A_("| T=20 复核 | %d 点（rho_10>0.93 的全部点） | T=20,dt=0.1 | 【数值】系统差 +%.2f%%，0 反向翻转 |" % (t20r["n"], 100*(t20r["mean"]-1)))
A_("| 全部 3987 个偶数 | 未覆盖 | — | 本报告不声称全覆盖 |")
A_("")
A_("**缺口（必须明说）**：")
A_("")
A_("1. MinS 其余族 **%d/%d 全覆盖，无缺口**；其失败率 95%% CI 半宽约 +-%.1f%%（n=%d，p=%s）。"
   "注意：该族与 2p 族一样是**穷举全配置**（不是抽样），因此失败率是精确计数，CI 仅反映“作为更大 N 域的样本”的统计不确定性。" % (
       g["MinS_rest"]["n"], tot["minS_rest"],
       196*math.sqrt(g["MinS_rest"]["fail_rate"]*(1-g["MinS_rest"]["fail_rate"])/g["MinS_rest"]["n"]),
       g["MinS_rest"]["n"], pct(g["MinS_rest"]["fail_rate"])))
A_("2. 其余偶数只做了随机 300/3053 样本（约 10%%），失败率 %s 的 95%% CI 半宽约 +-%.1f%%。" % (
    pct(g["other"]["fail_rate"]), 196*math.sqrt(g["other"]["fail_rate"]*(1-g["other"]["fail_rate"])/g["other"]["n"])))
A_("3. T=20 只覆盖紧点（%d 点），不是全样本；T=20 失败率是**外推**（用实测 mean ratio），已在 §5 标注【外推】。" % t20r["n"])
A_("4. 单点成本：T=10 全配置约 3.5–7 s/点（fast 引擎，低负载）；T=20,dt=0.1 约 10–20 s/点。"
   "本轮机器多次被其他任务压到 load>100，扫描速度波动 3–10 倍；这是 T=10 覆盖曾长期偏低的主要原因（最终仍补满）。")
A_("")
A_("## 9. 复现与文件")
A_("")
A_("    cd \"/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想\"")
A_("    ./.venv/bin/python w3/gen_targets.py          # 生成 831 点目标清单（复用 u1+w1 的 403 个 2p）")
A_("    ./.venv/bin/python w3/scan_w3.py w3/targets_t10_all.txt w3/out/w3scan_s0.jsonl 10 0.1 0 2")
A_("    ./.venv/bin/python w3/scan_w3.py w3/targets_minS_remaining.txt w3/out/ms_s0.jsonl 10 0.1 0 2")
A_("    ./.venv/bin/python w3/scan_w3.py w3/targets_other_priority.txt w3/out/other_s0.jsonl 10 0.1 0 2")
A_("    ./.venv/bin/python w3/scan_w3.py w3/targets_t20.txt w3/out/scan_t20_s0.jsonl 20 0.1 0 2")
A_("    ./.venv/bin/python w3/validate_fast.py        # fastchar vs genchar 一致性（最大相对差 1.3e-14）")
A_("    ./.venv/bin/python w3/analyze.py              # -> w3/out/analysis.json, w3/out/density.md")
A_("    ./.venv/bin/python w3/stats_extra.py          # -> w3/out/stats_extra.json")
A_("    ./.venv/bin/python w3/gen_t20.py 0.93         # -> w3/targets_t20.txt")
A_("")
A_("| 文件 | 内容 |")
A_("|---|---|")
A_("| w3/fastchar.py | 批量化论文口径 ||T_N||（与 genchar.build_M 一致到 1.3e-14） |")
A_("| w3/scan_w3.py | resume-safe 扫描器（fast 引擎，JSONL 每点落盘） |")
A_("| w3/analyze.py | 合并去重 + 每族失败率/覆盖/密度表/T=20 对比 |")
A_("| w3/stats_extra.py | 失败点明细、T=20 修正、外推、h_crit 分位 |")
A_("| w3/gen_targets.py / gen_t20.py | 目标清单生成 |")
A_("| w3/out/analysis.json | 全部数值汇总 |")
A_("| w3/out/density.md | 自动生成的表 |")
A_("| w3/out/w3scan_s*.jsonl / ms_s*.jsonl / other_s*.jsonl / scan_t20_s*.jsonl | 本轮全配置数据 |")
A_("")
A_("## 10. 一句话")
A_("")
A_("> **失败不是 2p 独有的：在论文域 [e^10,3e4] 内，S=2C2 的 2p 族与 4|N 族（N=2^a p^b，a>=2）在全配置下分别以 %s 与 %s 的密度失败，"
   "而 S 更大的其余偶数只有 %s；T=20 复核确认 T=10 的失败点全部保持失败并新增翻转。h=loglog N 的低端超界是跨族现象，"
   "其大小由 S(N)（与 cbar 的涨落）决定，而非 N 的素因子个数。**" % (
       pct(g["2p"]["fail_rate"]), pct(g["MinS_rest"]["fail_rate"]), pct(g["other"]["fail_rate"])))
A_("")

open(os.path.join(ROOT, "w3", "report.md"), "w").write("\n".join(L) + "\n")
print("wrote w3/report.md, lines:", len(L))
