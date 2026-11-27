"""rig/r2/p_only.py -- the P-part alone of <T_N v_g, v_f>, with no operator build.
lhs_P = dt^2 * (2/phi) * sum_chi conj((A conj vg)_chi) (A conj vf)_chi ,
A[chi,i] = g_chi(s_i)/(1+s_i).  Compares against the full lhs in rig/r/matrix_element.json.
If the D+K parts are numerically zero this reproduces the full matrix element at a fraction
of the cost (no 2M-1-lag zeta/PN symbol construction).
"""
import sys, os, math, json, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r'), os.path.join(ROOT,'rig','r2')]:
    if p not in sys.path: sys.path.insert(0,p)
import ll_core as lc, riesz_f as RF, profiles as PR, run_conv as RC

N, ALPHA, BETA = 194, 0.06, 0.125
P97 = 97; CHI = lc.char_table(97)[0]; PHI = P97 - 1

def lhs_P(T, dt, prof, F, ngl_vg=400, ngl_vf=600):
    M = int(round(2*T/dt)) + 1
    t = -T + dt*np.arange(M)
    s = np.concatenate([ALPHA+1j*t, BETA+1j*t])
    t0 = time.time()
    A = RC.g_chi_batch(s, P97, CHI, chunk=2048) / (1.0 + s)[None, :]
    tA = time.time() - t0
    t0 = time.time()
    vg = PR.vg_of_s(prof, s, N, ALPHA, BETA, ngl=ngl_vg)
    vf = RF.v_fun(F, s, N, ALPHA, BETA, ngl=ngl_vf)
    tv = time.time() - t0
    av = A @ np.conj(vg); bv = A @ np.conj(vf)
    lhs = dt*dt*(2.0/PHI)*np.sum(np.conj(av)*bv)
    return complex(lhs), dict(M=M, tA=tA, tv=tv)

def main():
    P = PR.build_profiles(); prof = P['S1']; F = RF.FFun(N, 3.0, 10.0)
    ref = {r['T']: r for r in json.load(open(os.path.join(ROOT,'rig','r','matrix_element.json'))) if r['profile']=='S1'}
    for T in (20.0, 40.0, 80.0):
        lhs, info = lhs_P(T, 0.05, prof, F)
        r = ref[T]
        print('T=%4.0f  lhs_P=%+.12f  lhs_full=%+.12f  diff=%+.3e (rel %.2e)  [%s]' %
              (T, lhs.real, r['lhs'], lhs.real - r['lhs'], (lhs.real-r['lhs'])/r['lhs'], info), flush=True)

if __name__ == '__main__':
    main()
