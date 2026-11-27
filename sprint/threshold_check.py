"""独立交叉校验：delta_N 与 (S) 门槛台账。纯标准库，不依赖任何项目代码。"""
import json
import math

C2 = 0.6601618158468696


def odd_prime_factors(n):
    fs = []
    while n % 2 == 0:
        n //= 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        fs.append(n)
    return fs


def singular_series(N):
    s = 2 * C2
    for p in odd_prime_factors(N):
        s *= (p - 1) / (p - 2)
    return s


def delta(N, S):
    return math.sqrt(S / N) * math.log(N) ** 1.5


def Theta(eta):
    return 1 / (2 * math.sqrt(eta * (1 - eta)))


def eta(N, S, h):
    return h * h * math.log(N) ** 3 / (N * S)


rows = []
for N in [2986, 10006, 22054, 30030, 100000, 1000000, 10000000]:
    S = singular_series(N)
    d = delta(N, S)
    h_ll = math.log(math.log(N))
    e = eta(N, S, h_ll)
    th = Theta(e) if 0 < e <= 0.25 else None
    rows.append({
        "N": N,
        "S(N)": round(S, 10),
        "delta_N": d,
        "h=loglogN": round(h_ll, 6),
        "eta_N": e,
        "eta<=1/4": e <= 0.25,
        "Theta(eta)": th,
        "S-threshold(=delta*Theta)": d * th if th else None,
        "absolute S-threshold(=S/(2h sqrt(1-eta)))":
            S / (2 * h_ll * math.sqrt(1 - e)) if 0 < e < 1 else None,
    })

check = {
    "delta_30030": delta(30030, singular_series(30030)),
    "paper_value": 0.4323102395875476,
    "abs_diff": abs(delta(30030, singular_series(30030)) - 0.4323102395875476),
    "Theta_quarter": Theta(0.25),
    "2_over_sqrt3": 2 / math.sqrt(3),
    "delta_equals_S_over_h_times_sqrt_eta": max(
        abs(delta(N, singular_series(N)) -
            singular_series(N) / math.log(math.log(N)) *
            math.sqrt(eta(N, singular_series(N), math.log(math.log(N)))))
        for N in [2986, 10006, 22054, 30030, 100000, 1000000, 10000000]
    ) < 1e-12,
}

out = {"checks": check, "rows": rows}
with open("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/sprint/threshold_ledger.json", "w", encoding="utf-8") as f:
    json.dump(out, f, ensure_ascii=False, indent=2)

print("delta(30030) =", check["delta_30030"])
print("论文值      =", check["paper_value"])
print("绝对差      =", check["abs_diff"])
print("Theta(1/4)  =", check["Theta_quarter"], " 2/sqrt(3) =", check["2_over_sqrt3"])
print("delta = (S/h)sqrt(eta) 恒等式:", check["delta_equals_S_over_h_times_sqrt_eta"])
print()
print(f"{'N':>10} {'S(N)':>9} {'delta_N':>12} {'eta(h=loglog)':>15} {'Theta':>9} {'合格':>5}")
for r in rows:
    print(f"{r['N']:>10} {r['S(N)']:>9.4f} {r['delta_N']:>12.6f} "
          f"{r['eta_N']:>15.6g} {(r['Theta(eta)'] or float('nan')):>9.4f} "
          f"{str(r['eta<=1/4']):>5}")
