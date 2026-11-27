import json, math, time
import numpy as np
from scipy.optimize import minimize
import gcalc as G
import gfast as GF

PAPER = (4/53., 4/33., 3/11.)
PAPER_C = 3.37328
C0_paper = GF.constants_fast(*PAPER, 9/19., 0.5)['C_struct']

LO = 1.0/18.0
def fC(x, th, scen):
    al, be, ga = x
    return -GF.constants_fast(al, be, ga, 9/19., th, scen)['C_struct']

CONS = [
    {'type': 'ineq', 'fun': lambda x: x[0] - LO},
    {'type': 'ineq', 'fun': lambda x: x[1] - x[0] - 1e-4},
    {'type': 'ineq', 'fun': lambda x: x[2] - x[1] - 1e-4},
    {'type': 'ineq', 'fun': lambda x: 1.0/3.0 - x[2] - 1e-4},
    {'type': 'ineq', 'fun': lambda x: 1.0/6.0 - x[1] - 1e-4},
    {'type': 'ineq', 'fun': lambda x: x[1] + x[2] - 1.0/3.0 - 1e-4},
]
BNDS = [(LO, 1.0/6.0), (LO, 1.0/6.0), (LO, 1.0/3.0)]

def optimize_at(th, scen):
    starts = [(4/53., 4/33., 3/11.), (0.09, 0.13, 0.27), (0.06, 0.10, 0.30), (0.12, 0.15, 0.25)]
    best = None
    for s in starts:
        try:
            r = minimize(fC, np.array(s), args=(th, scen), method='SLSQP',
                         constraints=CONS, bounds=BNDS,
                         options=dict(maxiter=300, ftol=1e-10))
        except Exception:
            continue
        x = np.clip(r.x, [LO, LO, LO], [1/6., 1/6., 1/3.])
        # feasibility check
        feas = (x[0] >= LO-1e-9 and x[1] > x[0] and x[2] > x[1] and x[2] <= 1/3+1e-9
                and x[1] <= 1/6+1e-9 and x[1]+x[2] >= 1/3-1e-9)
        if feas:
            val = GF.constants_fast(*x, 9/19., th, scen)['C_struct']
            if best is None or val > best[0]:
                best = (val, tuple(float(v) for v in x))
    return best

def a_from_C(C, th):
    kap = G._switch_factor(th)
    L = C/(32.0*kap)
    tau = 1.0/(1.0+math.exp(L))
    return 1.0/(1.0-tau), tau

thetas = [0.5, 5/9., 0.55, 0.575, 0.60, 0.625, 0.65, 0.675, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 0.999, 1.0]
rows = []
for th in thetas:
    t0 = time.time()
    rec = dict(theta=th, switch=G._switch_factor(th))
    for scen in ('H2', 'H1'):
        out = optimize_at(th, scen)
        Cmax, par = out
        aopt, tau = a_from_C(Cmax, th)
        rec['C_'+scen] = Cmax; rec['par_'+scen] = par; rec['a_'+scen] = aopt; rec['tau_'+scen] = tau
        rec['a_'+scen+'_anch'] = a_from_C(Cmax - C0_paper + PAPER_C, th)[0]
    Cpap = GF.constants_fast(*PAPER, 9/19., th)['C_struct']
    rec['C_paperpar'] = Cpap
    rec['a_paperpar'] = a_from_C(Cpap, th)[0]
    rec['a_paperpar_anch'] = a_from_C(Cpap - C0_paper + PAPER_C, th)[0]
    rec['secs'] = time.time()-t0
    rows.append(rec)
    print("theta=%.4f sw=%.4f | C(H2)=%.4f a(H2)=%.4f anch=%.4f | C(H1)=%.4f a(H1)=%.4f | Cpap=%.4f apap=%.4f pars=%s [%.1fs]" % (
        th, rec['switch'], rec['C_H2'], rec['a_H2'], rec['a_H2_anch'], rec['C_H1'], rec['a_H1'],
        Cpap, rec['a_paperpar'], tuple(round(v,5) for v in rec['par_H2']), rec['secs']), flush=True)
    with open("scan_theta.json", "w") as fh:
        json.dump(dict(C0_paper=C0_paper, rows=rows), fh, indent=1)
print("saved scan_theta.json")
