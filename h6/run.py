"""h6/run.py -- verification runs for h5's general identity."""
import sys, os, math, time, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "h6"))
import lib as L

OUT = os.path.join(ROOT, "h6", "data")
os.makedirs(OUT, exist_ok=True)

def vnorm_disc(v, dt):
    return float(dt * np.sum(np.abs(v) ** 2))

def lhs_for(f, g, N, alpha, beta, T, dt):
    ts = -T + dt * np.arange(int(round(2 * T / dt)) + 1)
    vf = L.riesz_vec(f, N, alpha, beta, ts)
    vg = L.riesz_vec(g, N, alpha, beta, ts)
    t0 = time.time()
    sym = L.symbols(N, alpha, beta, T, dt)
    res = L.bilinear(vf, vg, N, alpha, beta, T, dt, sym=sym, return_parts=True)
    tn = time.time() - t0
    nf = vnorm_disc(vf, dt); ng = vnorm_disc(vg, dt)
    return res, nf, ng, tn

def bN(MB, N, Lam):
    B = 0.0
    for m in range(1, N):
        if math.gcd(m, N) != 1: continue
        bm = float(MB.f(np.array([m / N]))[0])
        if bm == 0.0: continue
        B += Lam[m] * bm * (Lam[N - m] - Lam[N + m])
    return B

def case_old(Ts=(80,), dt=0.05, tag="old"):
    """rig/r2 Hexagon window: f=b(194u), b=exp bump on m in [3,10]; g=S1 profile (0.8,1.2)."""
    N = 194; alpha = 0.06; beta = 0.125
    f = L.MBump(194, 3.0, 10.0)
    g = L.Prof(0.8, 1.2, "plateau", h=0.1)
    Lam = L.sieve_Lam(int(2.0 * N) + 20)
    B = bN(f, N, Lam)
    rhs = -B / N
    print("=== OLD (rig/r2) window: B_N=%.7f  -B_N/N=%.12f  [rig/r2: 0.0178539522]" % (B, rhs))
    print("    h5-RHS=%.12f  Kmax=%d  J(1)=%.3e" % (L.rhs_new(f, g, N, Lam=Lam), L.rhs_new(f, g, N, Lam=Lam, return_parts=True)["Kmax"], L.J_integral(f, g, 1)))
    for T in Ts:
        res, nf, ng, tn = lhs_for(f, g, N, alpha, beta, T, dt)
        z = res["lhs"]
        print("OLD T=%.0f dt=%.2f LHS=%+.10e  vs -B_N/N rel=%.2e   vs rig/r2 lhs(T=80)=0.0178690011 "
              "rel=%.2e  (||vf||^2=%.9f ||vg||^2=%.6f) [%.0fs]" %
              (T, dt, z.real, abs(z - rhs) / abs(rhs), abs(z.real - 0.017869001072998877) / 0.017869001072998877, nf, ng, tn))
        json.dump(dict(case="old", N=N, rhs=rhs, B=B, T=T, dt=dt, lhs=[z.real, z.imag],
                       nf=nf, ng=ng), open(os.path.join(OUT, tag + "_T%g.json" % T), "w"), indent=1)

def case_key(N=194, alpha=0.06, Ts=(10, 20, 40), dt=0.05, tag="key", m=12):
    """KEY: b_f=0.8, b_g=2.1 : l=+-1,+-2 and k=1,2 all present (tau-profiles)."""
    beta = 0.125
    # tau supports: u in (0.02,0.8) for f ; u in (0.85,2.1) for g
    f = L.TauProf(N, -math.log(N * 0.8), -math.log(N * 0.02), -math.log(N * 0.8) + 0.9, -math.log(N * 0.02) - 0.5, m=m, label="f")
    g = L.TauProf(N, -math.log(N * 2.1), -math.log(N * 0.85), -math.log(N * 2.1) + 0.25, -math.log(N * 0.85) - 0.25, m=m, label="g")
    print("=== KEY N=%d  b_f=%.4f a_f=%.4f  a_g=%.4f b_g=%.4f" % (N, f.b, f.a, g.a, g.b))
    r = L.rhs_new(f, g, N, return_parts=True)
    print("    Kmax=%d  RHS=%.12e   TP=%.12e TK=%.12e  J1=%.6e J2=%.6e" %
          (r["Kmax"], r["rhs"], r["TP"], r["TK"], L.J_integral(f, g, 1), L.J_integral(f, g, 2)))
    print("    part_l=%s" % ({k: round(float(v), 8) for k, v in sorted(r["part_l"].items())},))
    print("    part_k=%s" % ({k: round(float(v), 10) for k, v in r["part_k"].items()},))
    rows = []
    for T in Ts:
        res, nf, ng, tn = lhs_for(f, g, N, alpha, beta, T, dt)
        z = res["lhs"]; rel = abs(z - r["rhs"]) / abs(r["rhs"])
        print("KEY T=%3.0f dt=%.3f LHS=%+.12e  RHS=%+.12e  REL=%.3e   [P=%+.4e D=%+.4e K=%+.4e] "
              "||vf||^2_f=%.6f ||vf||^2_d=%.6f  ||vg||^2_f=%.6f ||vg||^2_d=%.6f [%.0fs]" %
              (T, dt, z.real, r["rhs"], rel, res["P"].real, res["D"].real, res["K"].real,
               L.norm_tau(f, N, alpha, beta), nf, L.norm_tau(g, N, alpha, beta), ng, tn))
        rows.append(dict(T=T, dt=dt, lhs=[z.real, z.imag], rel=rel, P=[res["P"].real, res["P"].imag],
                         D=[res["D"].real, res["D"].imag], K=[res["K"].real, res["K"].imag], nf=nf, ng=ng))
    json.dump(dict(case="key", N=N, alpha=alpha, rhs=r["rhs"], TP=r["TP"], TK=r["TK"], Kmax=r["Kmax"],
                   part_l={str(k): float(v) for k, v in r["part_l"].items()},
                   part_k={str(k): float(v) for k, v in r["part_k"].items()}, rows=rows),
              open(os.path.join(OUT, tag + ".json"), "w"), indent=1)


def case_keyb(N=194, alpha=0.06, Ts=(10, 20, 40), dt=0.05, tag="keyb", m=8, bg=2.1, bf=0.2, ag=0.3, af=0.02):
    """Well-conditioned KEY config: f narrow left (b_f, a_f), g wide right (a_g, b_g), b_f+b_g>2."""
    beta = 0.125
    Nf = float(N)
    tl_f, th_f = -math.log(Nf * bf), -math.log(Nf * af)
    tl_g, th_g = -math.log(Nf * bg), -math.log(Nf * ag)
    f = L.TauProf(N, tl_f, th_f, tl_f + 0.6 * (th_f - tl_f), th_f - 0.3 * (th_f - tl_f), m=m)
    g = L.TauProf(N, tl_g, th_g, tl_g + 0.3 * (th_g - tl_g), th_g - 0.3 * (th_g - tl_g), m=m)
    print("=== KEYB N=%d  f:(%.3f,%.3f) tau(%.3f,%.3f)  g:(%.3f,%.3f) tau(%.3f,%.3f)" %
          (N, f.a, f.b, tl_f, th_f, g.a, g.b, tl_g, th_g))
    r = L.rhs_new(f, g, N, return_parts=True)
    print("    Kmax=%d  RHS=%.12e   TP=%.12e TK=%.12e  J1=%.6e J2=%.6e" %
          (r["Kmax"], r["rhs"], r["TP"], r["TK"], L.J_integral(f, g, 1), L.J_integral(f, g, 2)))
    print("    part_l=%s" % ({k: round(float(v), 8) for k, v in sorted(r["part_l"].items())},))
    print("    part_k=%s" % ({k: round(float(v), 10) for k, v in r["part_k"].items()},))
    rows = []
    for T in Ts:
        res, nf, ng, tn = lhs_for(f, g, N, alpha, beta, T, dt)
        z = res["lhs"]; rel = abs(z - r["rhs"]) / abs(r["rhs"])
        rhs_nok2 = r["TP"] - r["part_k"][1]
        print("KEYB T=%3.0f dt=%.3f LHS=%+.12e RHS=%+.12e REL=%.3e  [P=%+.4e D=%+.4e K=%+.4e] "
              "||vf||2 f/d=%.6f/%.6f ||vg||2 f/d=%.6f/%.6f [%.0fs]" %
              (T, dt, z.real, r["rhs"], rel, res["P"].real, res["D"].real, res["K"].real,
               L.norm_tau(f, N, alpha, beta), nf, L.norm_tau(g, N, alpha, beta), ng, tn))
        print("        vs (TP-K1) [drop k=2]: rel=%.3e ;  vs (TP-K1-K2+K? )..." % (abs(z - rhs_nok2) / abs(rhs_nok2)))
        rows.append(dict(T=T, dt=dt, lhs=[z.real, z.imag], rel=rel, P=[res["P"].real, res["P"].imag],
                         D=[res["D"].real, res["D"].imag], K=[res["K"].real, res["K"].imag], nf=nf, ng=ng))
    json.dump(dict(case="keyb", N=N, alpha=alpha, rhs=r["rhs"], TP=r["TP"], TK=r["TK"], Kmax=r["Kmax"],
                   part_l={str(k): float(v) for k, v in r["part_l"].items()},
                   part_k={str(k): float(v) for k, v in r["part_k"].items()}, rows=rows),
              open(os.path.join(OUT, tag + ".json"), "w"), indent=1)

def case_keyc(N=194, alpha=0.06, Ts=(10, 20, 40), dt=0.05, tag="keyc", m=14, bg=2.1, bf=0.2, ag=0.3, af=0.02):
    """Well-conditioned KEY config with TauBump profiles (single poly bump in tau)."""
    beta = 0.125; Nf = float(N)
    f = L.TauBump(Nf, -math.log(Nf * bf), -math.log(Nf * af), m=m)
    g = L.TauBump(Nf, -math.log(Nf * bg), -math.log(Nf * ag), m=m)
    print("=== KEYC N=%d m=%d f:(%.4f,%.4f)tau(%.3f,%.3f) g:(%.4f,%.4f)tau(%.3f,%.3f)" %
          (N, m, f.a, f.b, f.tl, f.th, g.a, g.b, g.tl, g.th))
    r = L.rhs_new(f, g, N, return_parts=True)
    J1 = L.J_integral(f, g, 1); J2 = L.J_integral(f, g, 2)
    print("    Kmax=%d RHS=%.12e TP=%.12e TK=%.12e J1=%.6e J2=%.6e" % (r["Kmax"], r["rhs"], r["TP"], r["TK"], J1, J2))
    print("    part_l=%s" % ({k: round(float(v), 10) for k, v in sorted(r["part_l"].items())},))
    print("    part_k=%s" % ({k: round(float(v), 12) for k, v in r["part_k"].items()},))
    rows = []
    for T in Ts:
        res, nf, ng, tn = lhs_for(f, g, N, alpha, beta, T, dt)
        z = res["lhs"]; rel = abs(z - r["rhs"]) / abs(r["rhs"])
        print("KEYC T=%3.0f dt=%.3f LHS=%+.12e RHS=%+.12e REL=%.3e [P=%+.4e D=%+.4e K=%+.4e] "
              "|vf|2 f/d=%.6f/%.6f |vg|2 f/d=%.6f/%.6f [%.0fs]" %
              (T, dt, z.real, r["rhs"], rel, res["P"].real, res["D"].real, res["K"].real,
               L.norm_tau(f, N, alpha, beta), nf, L.norm_tau(g, N, alpha, beta), ng, tn))
        rows.append(dict(T=T, dt=dt, lhs=[z.real, z.imag], rel=rel, P=[res["P"].real, res["P"].imag],
                         D=[res["D"].real, res["D"].imag], K=[res["K"].real, res["K"].imag], nf=nf, ng=ng))
    json.dump(dict(case="keyc", N=N, alpha=alpha, m=m, bf=bf, bg=bg, af=af, ag=ag,
                   rhs=r["rhs"], TP=r["TP"], TK=r["TK"], Kmax=r["Kmax"], J1=J1, J2=J2,
                   part_l={str(k): float(v) for k, v in r["part_l"].items()},
                   part_k={str(k): float(v) for k, v in r["part_k"].items()}, rows=rows),
              open(os.path.join(OUT, tag + ".json"), "w"), indent=1)

if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "key"
    if what == "old": case_old()
    elif what == "key": case_key()
    elif what == "keyc":
        case_keyc()
    elif what == "n2986c":
        case_keyc(N=2986, alpha=1.0 / math.log(2986), Ts=(10, 20), dt=0.1, tag="n2986c")
    elif what == "keyb":
        case_keyb()
    elif what == "keyb40":
        case_keyb(Ts=(40, 80), dt=0.05, tag="keyb40")
    elif what == "n2986b2":
        case_keyb(N=2986, alpha=1.0 / math.log(2986), Ts=(10, 20), dt=0.1, tag="n2986b2")
    elif what == "keyfast":
        case_key(Ts=(10, 20), dt=0.05, tag="keyfast")
    elif what == "n2986":
        case_key(N=2986, alpha=1.0 / math.log(2986), Ts=(10, 20), dt=0.1, tag="n2986")
    elif what == "n2986b":
        case_key(N=2986, alpha=1.0 / math.log(2986), Ts=(20,), dt=0.05, tag="n2986b")
