"""rig/r2/p_only_run.py -- P-part-only convergence study at large T (cheap: no 2M-lag symbol build).
Rows are flagged p_only=true.  At T=80 the P-part reproduces the FULL matrix element to 6.5e-6
(relative 3.6e-4); the full runs at T=160/320 give the D+K tail directly, see conv_a.json.
"""
import sys, os, math, json, time, argparse
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r'), os.path.join(ROOT,'rig','r2')]:
    if p not in sys.path: sys.path.insert(0,p)
import ll_core as lc, riesz_f as RF, profiles as PR, run_conv as RC

N, ALPHA, BETA = 194, 0.06, 0.125
P97 = 97; CHI = lc.char_table(97)[0]; PHI = P97 - 1

def lhs_P(T, dt, prof, F, scale=1.0):
    M = int(round(2*T/dt)) + 1
    t = -T + dt*np.arange(M)
    s = np.concatenate([ALPHA+1j*t, BETA+1j*t])
    ngl_vg = int(max(400, 0.4*T+50)*scale); ngl_vf = int(max(600, 0.6*T+50)*scale)
    t0 = time.time()
    A = RC.g_chi_batch(s, P97, CHI, chunk=2048) / (1.0 + s)[None, :]
    tA = time.time() - t0
    t0 = time.time()
    vg = PR.vg_of_s(prof, s, N, ALPHA, BETA, ngl=ngl_vg)
    vf = RF.v_fun(F, s, N, ALPHA, BETA, ngl=ngl_vf)
    av = A @ np.conj(vg); bv = A @ np.conj(vf)
    lhs = dt*dt*(2.0/PHI)*np.sum(np.conj(av)*bv)
    tv = time.time() - t0
    rhs = -RF.B_N_F(N, F)/N
    row = dict(profile='S1', p_only=True, T=float(T), dt=float(dt), M=int(M),
               lhs=float(lhs.real), lhs_im=float(lhs.imag), rhs=float(rhs),
               ratio=float(lhs.real/rhs), ngl_vg=ngl_vg, ngl_vf=ngl_vf,
               tA=float(tA), tv=float(tv), t=time.strftime('%H:%M:%S'))
    return row

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--scale', type=float, default=1.0)
    a = ap.parse_args()
    P = PR.build_profiles(); prof = P['S1']; F = RF.FFun(N, 3.0, 10.0)
    rows = json.load(open(a.out)) if os.path.exists(a.out) else []
    for job in a.jobs.split(','):
        T, dt = [float(x) for x in job.split(':')]
        row = lhs_P(T, dt, prof, F, scale=a.scale)
        print(json.dumps(row), flush=True)
        rows = [r for r in rows if not (r.get('p_only') and abs(r['T']-T) < 1e-9 and abs(r['dt']-dt) < 1e-12 and abs(r.get('scale',1.0)-a.scale)<1e-12)]
        row['scale'] = a.scale
        rows.append(row)
        json.dump(rows, open(a.out, 'w'), indent=1)
    print('DONE', flush=True)

if __name__ == '__main__':
    main()
