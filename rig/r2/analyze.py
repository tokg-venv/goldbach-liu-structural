"""rig/r2/analyze.py -- task-18: error analysis + conditional theorem numbers.
Reads all measured rows, separates truncation (T) from discretisation (dt) error,
extrapolates lhs_inf, and prints/persists everything the report needs.
"""
import sys, os, math, json, glob
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT, 'routeb'), os.path.join(ROOT, 'certify'), os.path.join(ROOT, 'rig', 'r'), os.path.join(ROOT, 'rig', 'r2')]:
    if p not in sys.path:
        sys.path.insert(0, p)
import ll_core as lc
import riesz_f as RF
import profiles as PR

N, ALPHA, BETA = 194, 0.06, 0.125
A0, A1 = 3.0, 10.0


def load_all():
    full, ponly = {}, {}
    # previous round (full operator), S1 only
    prev = json.load(open(os.path.join(ROOT, 'rig', 'r', 'matrix_element.json')))
    for r in prev:
        if r.get('profile') == 'S1':
            full[(round(r['T'], 6), round(r['dt'], 6))] = r
    for f in glob.glob(os.path.join(ROOT, 'rig', 'r2', '*.json')):
        base = os.path.basename(f)
        if base in ('analysis.json', 'tail_mass.json', 'profiles.json'):
            continue
        try:
            data = json.load(open(f))
        except Exception:
            continue
        if not isinstance(data, list):
            continue
        for r in data:
            if r.get('profile') != 'S1' or 'T' not in r:
                continue
            key = (round(float(r['T']), 6), round(float(r['dt']), 6))
            if r.get('p_only'):
                ponly[key] = r
            else:
                full.setdefault(key, r)
    return full, ponly


def table(tag, rows):
    print('\n--- %s ---' % tag)
    print('   T      dt        lhs                 ratio        |ratio-1|')
    for k in sorted(rows):
        r = rows[k]
        print('  %6.1f  %7.4f  %.14f  %.9f  %.2e' %
              (r['T'], r['dt'], r['lhs'], r['lhs'] / r['rhs'], abs(r['lhs'] / r['rhs'] - 1)))


def dt_analysis(rows):
    """For each T with several dt: report deviations from the smallest-dt value."""
    byT = {}
    for (T, dt), r in rows.items():
        byT.setdefault(T, {})[dt] = r['lhs']
    out = {}
    print('\n--- discretisation: lhs(T, dt) - lhs(T, dt_min) ---')
    for T in sorted(byT):
        d = byT[T]; dts = sorted(d)
        if len(dts) < 2:
            continue
        ref = d[dts[0]]
        devs = {str(dt): d[dt] - ref for dt in dts[1:]}
        out[str(T)] = dict(dt_min=dts[0], lhs_min=ref, dev={k: float(v) for k, v in devs.items()})
        print('  T=%6.1f  dt_min=%.4f  ' % (T, dts[0]) +
              '  '.join('lhs(%.4f)-lhs(min)=%+.2e (rel %.2e)' % (dt, devs[str(dt)], devs[str(dt)] / ref) for dt in dts[1:]))
    return out


def converged_series(rows):
    """per T: take the smallest available dt as the dt-converged lhs (justified when the
    two smallest-dt values agree at the quoted level); flag how converged it is."""
    byT = {}
    for (T, dt), r in rows.items():
        byT.setdefault(T, {})[dt] = (r['lhs'], r['rhs'])
    Ts, lhs, conv = [], [], []
    for T in sorted(byT):
        d = byT[T]; dts = sorted(d)
        lhs.append(d[dts[0]][0]); Ts.append(T)
        conv.append(dts[0])
    return np.array(Ts), np.array(lhs), conv, byT


def truncation_extrapolate(ts, ls, rhs):
    r = ls / rhs          # ratio sequence
    e = r - 1.0
    print('\n--- truncation: ratio(T) (dt-converged) ---')
    for t, rr, ee in zip(ts, r, e):
        print('  T=%6.1f  ratio=%.9f  ratio-1=%+.3e' % (t, rr, ee))
    d = np.diff(r)
    print('  increments of ratio:', ' '.join('%+.2e' % x for x in d))
    est = {}
    # Aitken
    if len(r) >= 3:
        den = (r[-1]-r[-2]) - (r[-2]-r[-3])
        if abs(den) > 0:
            est['aitken'] = float(r[-1] - (r[-1]-r[-2])**2/den)
    # geometric increments
    if len(r) >= 3 and d[-2] != 0:
        q = d[-1]/d[-2]
        if 0 < q < 1:
            est['geom_incr'] = float(r[-1] + d[-1]*q/(1-q))
    # least-squares exp decay of the error: ratio-1 = c e^{-g T}
    if len(r) >= 3:
        best = None
        for g in np.linspace(1e-3, 0.6, 600):
            X = np.column_stack([np.ones(len(ts)), np.exp(-g*ts)])
            coef, *_ = np.linalg.lstsq(X, r, rcond=None)
            rms = float(np.sqrt(np.mean((X@coef - r)**2)))
            if best is None or rms < best[0]:
                best = (rms, g, float(coef[0]))
        est['exp_fit'] = best[2]
        print('  exp fit: ratio_inf=%.7f  gamma=%.4f  rms=%.1e' % (best[2], best[1], best[0]))
    if len(r) >= 5:
        best = None
        for g in np.linspace(1e-3, 0.5, 120):
            for w in np.linspace(0.01, 0.6, 200):
                B = np.column_stack([np.exp(-g*ts)*np.cos(w*ts), np.exp(-g*ts)*np.sin(w*ts)])
                X = np.column_stack([np.ones(len(ts)), B])
                coef, *_ = np.linalg.lstsq(X, r, rcond=None)
                rms = float(np.sqrt(np.mean((X@coef - r)**2)))
                if best is None or rms < best[0]:
                    best = (rms, g, w, float(coef[0]))
        est['exp_cos_fit'] = best[3]
        print('  exp*cos fit: ratio_inf=%.7f  gamma=%.4f omega=%.4f rms=%.1e' % (best[3], best[1], best[2], best[0]))
    print('  extrapolations of ratio_inf:', {k: '%.7f' % v for k, v in est.items()})
    return est


def tail_mass_check():
    p = os.path.join(ROOT, 'rig', 'r2', 'tail_mass.json')
    return json.load(open(p)) if os.path.exists(p) else {}


def theorem_numbers():
    F = RF.FFun(N, A0, A1)
    B = RF.B_N_F(N, F)
    vf = math.sqrt(RF.norm_formula(F, N, ALPHA, BETA))
    vg = math.sqrt(PR.norm2(PR.build_profiles()['S1'], N, ALPHA, BETA))
    rhs = -B / N
    bound = abs(B) / (N * vf * vg)
    print('\n--- conditional bound (N=194, b on [3,10], S1, alpha=0.06, beta=0.125) ---')
    print('  B_N=%+.8f  ||v_f||=%.8f  ||v_g||=%.8f' % (B, vf, vg))
    print('  -B_N/N=%.12f   ||T_N|| >= %.8f' % (rhs, bound))
    kp = json.load(open(os.path.join(ROOT, 'rig', 'r', 'kpart.json')))
    tab = []
    for entry in kp['bounds']:
        Nn, a0, a1, Bn, vfn = entry['N'], entry['a0'], entry['a1'], entry['B'], entry['vf']
        vgn = entry['rows']['S1']['norm_vg']
        bnd = abs(Bn) / (Nn * vfn * vgn)
        tab.append(dict(N=Nn, a0=a0, a1=a1, B=Bn, vf=vfn, vg=vgn, bound=bnd))
        print('  N=%3d b[%.1f,%.1f]: B=%+.5f vf=%.5f vg=%.4f => bound %.6f' % (Nn, a0, a1, Bn, vfn, vgn, bnd))
    # (S)/(R) scale
    comp = []
    for ent in tab:
        Nn = ent['N']; bnd = ent['bound']
        S = lc.S_ser(Nn); h = math.log(math.log(Nn)); dR = math.sqrt(S / Nn) * math.log(Nn)**1.5
        comp.append(dict(N=Nn, S=float(S), S_req=S / (2 * h), delta_R=float(dR), lower=bnd))
        print('  N=%3d: S=%.5f  (S) needs ||T_N||<=%.4f ; (R) needs <=%.4f ; our lower bound %.4f' %
              (Nn, S, S / (2 * h), dR, bnd))
    return dict(B=float(B), vf=vf, vg=vg, rhs=float(rhs), bound=float(bound), table=tab, comp=comp)


def main():
    full, ponly = load_all()
    out = {}
    table('full operator T_N (dt=0.05)', full)
    table('P-part only', ponly)
    out['full'] = {'T': [r['T'] for r in full.values()], 'rows': list(full.values())}
    out['ponly'] = {'rows': list(ponly.values())}
    out['disc'] = dt_analysis(ponly)
    ts, ls, conv, byT = converged_series(ponly)
    rhs = ls[0] / (ponly[list(sorted(ponly))[0]]['lhs'] / ponly[list(sorted(ponly))[0]]['rhs'])
    rhs = list(ponly.values())[0]['rhs']
    out['converged'] = dict(T=ts.tolist(), dt=conv, lhs=ls.tolist(), ratio=(ls / rhs).tolist())
    out['trunc'] = truncation_extrapolate(ts, ls, rhs)
    out['tail_mass'] = tail_mass_check()
    out['theorem'] = theorem_numbers()
    json.dump(out, open(os.path.join(ROOT, 'rig', 'r2', 'analysis.json'), 'w'), indent=1, default=float)
    print('\nwrote rig/r2/analysis.json')


if __name__ == '__main__':
    main()
