"""E0：用项目已有的 129 点逐点表 + T=20 对照，零新计算地判定
   1) 1.1547 巧合是否被逐点数据支持
   2) 最紧 (S)（eta=1/4）的数值真伪
   3) 离散化 dt 混杂是否污染了 c≈1.14
   4) T 截断外推 c_inf 与 (R)/(S) 的关系
纯标准库 + numpy，不重跑任何算子。
"""
import csv
import json
import math
import statistics
from pathlib import Path

import numpy as np

ROOT = Path("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
CSV = ROOT / "s/c/data/results.csv"
SUMMARY = ROOT / "s/b/summary.json"
OUT = ROOT / "sprint/e0_analysis.json"

THETA_Q = 2 / math.sqrt(3)  # 1.1547005383792517

rows = []
with CSV.open() as f:
    for r in csv.DictReader(f):
        N = int(r["N"])
        d = {k: float(v) for k, v in r.items() if k != "N"}
        d["N"] = N
        d["c"] = d["norm"] / d["delta"]
        h = math.log(math.log(N))
        eta = h * h * math.log(N) ** 3 / (N * d["S"])
        d["h_loglog"] = h
        d["eta"] = eta
        d["eta_valid"] = 0 < eta <= 0.25
        d["Theta"] = 1 / (2 * math.sqrt(eta * (1 - eta))) if 0 < eta <= 0.5 else None
        d["rho"] = d["c"] / d["Theta"] if d["Theta"] else None
        d["tight_S_fail"] = d["c"] > THETA_Q
        d["R_fail"] = d["c"] > 1.0
        d["in_paper_domain"] = N > math.exp(10)
        rows.append(d)


def stats(vals):
    a = np.asarray(vals, dtype=float)
    return {
        "n": int(a.size),
        "mean": float(a.mean()),
        "median": float(np.median(a)),
        "std": float(a.std(ddof=1)) if a.size > 1 else 0.0,
        "min": float(a.min()),
        "max": float(a.max()),
    }


c_all = stats([r["c"] for r in rows])
dt_groups = {}
for dt in sorted({r["dt"] for r in rows}):
    g = [r for r in rows if r["dt"] == dt]
    dt_groups[str(dt)] = {
        **stats([r["c"] for r in g]),
        "N_range": [min(r["N"] for r in g), max(r["N"] for r in g)],
    }

# 论文适用域 N>e^10
in_dom = [r for r in rows if r["in_paper_domain"]]
# eta<=1/4 的合格点
valid = [r for r in rows if r["eta_valid"]]
valid_dom = [r for r in valid if r["in_paper_domain"]]

# 最紧 (S)：c <= 1.1547005
tight = {
    "all": {
        "n": len(rows),
        "fail": sum(r["tight_S_fail"] for r in rows),
        "pass": sum(not r["tight_S_fail"] for r in rows),
        "fail_fraction": sum(r["tight_S_fail"] for r in rows) / len(rows),
    },
    "paper_domain": {
        "n": len(in_dom),
        "fail": sum(r["tight_S_fail"] for r in in_dom),
        "fail_fraction": sum(r["tight_S_fail"] for r in in_dom) / len(in_dom) if in_dom else None,
    },
    "eta_valid": {
        "n": len(valid),
        "fail": sum(r["tight_S_fail"] for r in valid),
        "fail_fraction": sum(r["tight_S_fail"] for r in valid) / len(valid) if valid else None,
    },
}

# (R)：c <= 1
R_fail = sum(r["R_fail"] for r in rows)

# 按 S(N) 分层：2p 型（S≈1.3204）vs 其余
twop = [r for r in rows if r["S"] < 1.35]
other = [r for r in rows if r["S"] >= 1.35]
sstrata = {
    "2p_like_S<1.35": {**stats([r["c"] for r in twop]), "mean_S": statistics.mean(r["S"] for r in twop)},
    "other_S>=1.35": {**stats([r["c"] for r in other]), "mean_S": statistics.mean(r["S"] for r in other)},
}

# 斜率拟合 c ~ a*loglog(N) + b
x = np.array([math.log(math.log(r["N"])) for r in rows])
y = np.array([r["c"] for r in rows])
a, b = np.polyfit(x, y, 1)
resid = y - (a * x + b)
sigma = float(np.sqrt(np.mean(resid ** 2)))
# 只有论文域内的点
xd = np.array([math.log(math.log(r["N"])) for r in in_dom])
yd = np.array([r["c"] for r in in_dom])
a_d, b_d = np.polyfit(xd, yd, 1) if len(xd) > 2 else (None, None)

# T=20 对照与外推
with SUMMARY.open() as f:
    summ = json.load(f)
t10 = next(r for r in summ["rows"] if r["N"] == 22054)
t20 = summ["T20_control_N22054"]
delta_22054 = t10["delta"]
c10 = t10["normT"] / delta_22054
c20 = t20["normT"] / delta_22054
d = c20 - c10
extrap = {
    "N": 22054,
    "delta": delta_22054,
    "normT_T10": t10["normT"],
    "normT_T20": t20["normT"],
    "c_T10": c10,
    "c_T20": c20,
    "T_bias_percent": 100 * d / c10,
    "T_bias_sign": "T 增大使 ‖T‖ 增大（T=10 低估）" if d > 0 else "T 增大使 ‖T‖ 减小",
    "c_inf_linear_1_over_T": 2 * c20 - c10,
    "c_inf_geometric": c20 + d,
    "c_inf_floor": min(2 * c20 - c10, c20 + d),
    "tight_S_threshold": THETA_Q,
    "tight_S_PASS_if_c_inf_below": "c_inf < 1.1547005",
}

# 六个标准配置点（dt=0.1）的逐点判定
six = [{
    "N": r["N"],
    "normT": r["normT"],
    "delta": r["delta"],
    "c": r["normT_over_delta"],
    "thr_tight_S": r["delta"] * THETA_Q,
    "ratio_thr_reported": r["ratio_thr"],
    "ratio_thr_recomputed": r["normT_over_delta"] / THETA_Q,
    "tight_S": "PASS" if r["normT_over_delta"] <= THETA_Q else "FAIL",
} for r in summ["rows"]]

out = {
    "theta_quarter": THETA_Q,
    "c_all_129": c_all,
    "dt_groups": dt_groups,
    "paper_domain_N_gt_e10": {"n": len(in_dom), "c": stats([r["c"] for r in in_dom])},
    "eta_valid": {"n": len(valid), "N_min": min(r["N"] for r in valid),
                  "rho": stats([r["rho"] for r in valid])},
    "eta_valid_and_in_domain": {"n": len(valid_dom)},
    "tight_S": tight,
    "R_fail_count": R_fail,
    "S_strata": sstrata,
    "slope_c_vs_loglogN": {
        "a_all": float(a), "b_all": float(b), "sigma_all": sigma,
        "a_paper_domain": float(a_d) if a_d is not None else None,
        "threshold_a": 0.05,
    },
    "T_extrapolation": extrap,
    "six_standard_points": six,
    "per_point": [{
        "N": r["N"], "dt": r["dt"], "S": r["S"], "delta": r["delta"],
        "norm": r["norm"], "c": r["c"], "eta": r["eta"],
        "eta_valid": r["eta_valid"], "Theta": r["Theta"], "rho": r["rho"],
        "tight_S_fail": r["tight_S_fail"], "in_paper_domain": r["in_paper_domain"],
    } for r in rows],
}
with OUT.open("w", encoding="utf-8") as f:
    json.dump(out, f, ensure_ascii=False, indent=2)

print("=== 129 点 c=‖T‖/δ_N ===")
print({k: round(v, 5) for k, v in c_all.items()})
print("\n=== 按 dt 分组（检查离散化混杂）===")
for k, v in dt_groups.items():
    print(f"dt={k}: n={v['n']:>3} mean={v['mean']:.5f} median={v['median']:.5f} std={v['std']:.5f} N={v['N_range']}")
print("\n=== 最紧 (S) 逐点判定（门槛 1.1547005）===")
for k, v in tight.items():
    print(k, v)
print(f"(R) 失败点数 c>1: {R_fail}/{len(rows)}")
print("\n=== 𝔖 分层 ===")
for k, v in sstrata.items():
    print(f"{k}: n={v['n']} mean_c={v['mean']:.5f} mean_S={v['mean_S']:.4f}")
print(f"\n=== 斜率 c~a·loglogN: a={a:.5f}, sigma={sigma:.5f}; 论文域内 a={a_d} ===")
print("\n=== T 截断外推 (N=22054) ===")
for k, v in extrap.items():
    print(f"  {k}: {v}")
print("\n=== 6 个 dt=0.1 标准点，最紧 (S) 逐点 ===")
for s in six:
    print(f"  N={s['N']:>6} c={s['c']:.5f} c/1.1547={s['ratio_thr_recomputed']:.5f} {s['tight_S']}")
