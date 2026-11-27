
import numpy as np, math, sys, os, json
D = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/r/h"

def sgn_det(M2, c, z, n, Imat):
    A = Imat - c * z * M2
    s, ld = np.linalg.slogdet(A)
    return float(np.real(s)), float(ld)

def scan_file(fn):
    d = np.load(os.path.join(D, fn))
    M = d["M"]; delta = float(d["delta"]); n = M.shape[0]; ev = d["ev"]
    Imat = np.eye(n)
    M2 = M @ M; c = 4.0 / delta**2
    print(f"=== {fn}: n={n} delta={delta:.6f} ||T||={np.abs(ev).max():.6f} c={c:.5f}")
    # consistency: det sign from LU vs product formula at a few z
    for q in [0.1, 0.3, 0.5, 0.7]:
        z = q*(1-q)
        s1, _ = sgn_det(M2, c, z, n, Imat)
        prod = np.prod(1 - c*z*ev**2)
        print(f"   q={q}: LU sign={s1:+.3f}  product det(sign)={np.sign(prod):+.3f} log|prod|={math.log(abs(prod)):.4f}")
    # real zero search
    nq = 1201
    q = np.linspace(1e-5, 1 - 1e-5, nq)
    sg = np.empty(nq)
    for i, qq in enumerate(q):
        sg[i], _ = sgn_det(M2, c, qq*(1-qq), n, Imat)
    zeros = []
    for i in range(nq-1):
        if sg[i]*sg[i+1] < 0:
            a, b = q[i], q[i+1]; sa = sg[i]
            for _ in range(50):
                m = 0.5*(a+b); sm, _ = sgn_det(M2, c, m*(1-m), n, Imat)
                if sa*sm <= 0: b = m
                else: a = m; sa = sm
            zeros.append(0.5*(a+b))
    print(f"  (A) DIRECT LU det scan: {len(zeros)} real zeros of X_N in (0,1)")
    print("      q = " + ", ".join(f"{v:.8f}" for v in zeros))
    if zeros:
        print(f"      q_max = {max(zeros):.8f}  eta_actual = {1-max(zeros):.8f}")
    # critical line: z=1/4+t^2
    Tmax, dstep = 30.0, 0.01
    tt = np.arange(0.0, Tmax+1e-12, dstep)
    sg2 = np.empty(len(tt))
    for i, t in enumerate(tt):
        sg2[i], _ = sgn_det(M2, c, 0.25 + t*t, n, Imat)
    tz = []
    for i in range(len(tt)-1):
        if sg2[i]*sg2[i+1] < 0:
            a, b = tt[i], tt[i+1]; sa = sg2[i]
            for _ in range(50):
                m = 0.5*(a+b); sm, _ = sgn_det(M2, c, 0.25+m*m, n, Imat)
                if sa*sm <= 0: b = m
                else: a = m; sa = sm
            tz.append(0.5*(a+b))
    print(f"  (B) DIRECT zeros on Re q=1/2: {len(tz)} for 0<t<{Tmax}")
    print("      t = " + ", ".join(f"{v:.6f}" for v in tz[:24]))
    amu = np.sort(np.abs(ev)[np.abs(ev) > 0])[::-1]
    closed_t = sorted([0.5*math.sqrt(max(0.0,(delta/mu)**2 - 1)) for mu in amu if mu < delta])
    print(f"  (C) closed form (Prop 6.3) critical t: " + ", ".join(f"{v:.6f}" for v in closed_t[:24]))
    exc = amu[amu > delta]
    qs = []
    for mu in exc:
        r = math.sqrt(1-(delta/mu)**2); qs += [(1-r)/2,(1+r)/2]
    qs = sorted(qs)
    print(f"      closed-form real zeros ({len(qs)}): " + ", ".join(f"{v:.6f}" for v in qs))
    return dict(n=n, delta=delta, norm=float(np.abs(ev).max()), n_exc=int(len(exc)),
                real_zeros=[float(v) for v in zeros], crit_t=[float(v) for v in tz],
                closed_t=[float(v) for v in closed_t], closed_q=[float(v) for v in qs])

if __name__ == "__main__":
    out = {}
    for fn in sys.argv[1:]:
        out[fn] = scan_file(fn)
    print(json.dumps(out, indent=1))
