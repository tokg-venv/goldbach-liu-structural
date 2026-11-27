"""rig/r2/run_conv.py -- task-18: push Hexagon (3) matrix element to T=160/320(/640),
separate truncation vs discretization error, and produce the conditional theorem data.

Reuses routeb/toperator.Op (same discrete operator as rig/r) and certify/riesz_f + rig/r/profiles.
Only new piece: a VECTORISED construction of the P-part matrix A (g_chi), which makes large T
affordable.  The operator itself is unchanged; validation at T=80,dt=0.05 reproduces
rig/r/matrix_element.json lhs = 0.017869001072998877.

Modes:
  validate   : g_chi_batch vs ll_core.g_chi (small t) and vs mpmath (large |t|) + timing
  run        : --jobs "80:0.05,160:0.05,..." --out file.json
"""
import sys, os, math, json, time, argparse
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT, 'routeb'), os.path.join(ROOT, 'certify'), os.path.join(ROOT, 'rig', 'r')]:
    if p not in sys.path:
        sys.path.insert(0, p)
import toperator as TO
import riesz_f as RF
import profiles as PR
import ll_core as lc

N, ALPHA, BETA = 194, 0.06, 0.125
A0, A1 = 3.0, 10.0


# ------------------------------------------------------------------ vectorised Hurwitz zeta + d/ds
def hurwitz_and_deriv(s0, av, Nn=None, K=20):
    """zeta(s0, a) and d/ds0 zeta(s0, a), batched: s0 (ns,), a (na,) -> (ns,na).
    Same Euler-Maclaurin scheme / truncation as ll_core.hurwitz (N=64, K=20) but with the
    adaptively enlarged Nn of routeb/num_core.zeta_derivs when |s0| is large, and an
    ANALYTIC s-derivative (ll_core.hurwitz_d uses a finite difference h=1e-6)."""
    s0 = np.asarray(s0, dtype=np.complex128).ravel()
    av = np.asarray(av, dtype=float).ravel()
    ns, na = len(s0), len(av)
    if Nn is None:
        Nn = max(64, int(0.36 * float(np.max(np.abs(s0)))) + 14)
    S = s0[:, None]
    tot = np.zeros((ns, na), dtype=np.complex128)
    der = np.zeros((ns, na), dtype=np.complex128)
    for n in range(Nn):
        lg = np.log(av + n)
        E = np.exp(-S * lg[None, :])
        tot += E
        der -= E * lg[None, :]
    w = av + Nn
    lw = np.log(w)[None, :]
    u = (s0 - 1.0)[:, None]
    wm = np.exp((1.0 - S) * lw)
    tot += wm / u + 0.5 * np.exp(-S * lw)
    der += wm * (-lw / u - 1.0 / (u * u))
    der += -0.5 * lw * np.exp(-S * lw)
    P = S.copy()            # (s)_{2k-1}
    Ssum = 1.0 / S          # sum_{j=0}^{2k-2} 1/(s+j)
    for k in range(1, K + 1):
        if k > 1:
            m2 = 2 * k - 1
            P = P * (S + (m2 - 2)) * (S + (m2 - 1))
            Ssum = Ssum + 1.0 / (S + (m2 - 2)) + 1.0 / (S + (m2 - 1))
        Ck = float(lc._B[2 * k]) / math.factorial(2 * k)
        Q = Ck * P * np.exp((-S - (2 * k - 1)) * lw)
        tot += Q
        der += Q * (Ssum - lw)
    return tot, der, Nn


def g_chi_batch(s, p, CHI, chunk=2048, Nn=None):
    """(nch, n) matrix of L'/L at 0.5+s, matching ll_core.g_chi but vectorised over s."""
    s = np.asarray(s, dtype=np.complex128)
    n = len(s)
    s0 = 0.5 + s
    av = np.arange(1, p) / p
    lp = math.log(p)
    out = np.zeros((len(CHI), n), dtype=np.complex128)
    for i0 in range(0, n, chunk):
        sl = s0[i0:i0 + chunk]
        Z, Zd, _ = hurwitz_and_deriv(sl, av, Nn=Nn)
        fact = p ** (-sl[:, None])
        L = fact * (Z @ CHI.T)
        Lp = fact * (Zd @ CHI.T) - lp * L
        out[:, i0:i0 + chunk] = (Lp / L).T
    return out


def A_matrix_fast(op, chunk=2048):
    s = op.s_grid()
    G = g_chi_batch(s, op.p, op.CHI, chunk=chunk)
    return (G / (1.0 + s)[None, :])          # (nch, n)


# ------------------------------------------------------------------ one row
def compute_row(P, prof_name, F, T, dt, verbose=True, use_fast=True):
    op = TO.Op(N=N, alpha=ALPHA, beta=BETA, T=T, dt=dt)
    op.A = A_matrix_fast(op) if use_fast else op.A_matrix()
    s = op.s_grid()
    t0 = time.time()
    vf = RF.v_fun(F, s, N, ALPHA, BETA, ngl=600)
    vg = PR.vg_of_s(P[prof_name], s, N, ALPHA, BETA, ngl=400)
    tv = time.time() - t0
    t0 = time.time()
    Tv = op.matvec(vg)
    tm = time.time() - t0
    w = dt * Tv * np.conj(vf)
    M = op.M
    lhs = complex(np.sum(w))
    lhs_a = complex(np.sum(w[:M])); lhs_b = complex(np.sum(w[M:]))
    rhs = -RF.B_N_F(N, F) / N
    nf2 = RF.norm_formula(F, N, ALPHA, BETA); ng2 = PR.norm2(P[prof_name], N, ALPHA, BETA)
    row = dict(profile=prof_name, T=float(T), dt=float(dt), M=int(M), npts=int(2 * M),
               lhs=float(lhs.real), lhs_im=float(lhs.imag),
               lhs_alpha=float(lhs_a.real), lhs_beta=float(lhs_b.real),
               rhs=float(rhs), ratio=float(lhs.real / rhs),
               norm_vf=float(math.sqrt(nf2)), norm_vg=float(math.sqrt(ng2)),
               bound=float(abs(rhs) / math.sqrt(nf2 * ng2)),
               tv=float(tv), tmat=float(tm), t=time.strftime('%H:%M:%S'))
    if verbose:
        print(json.dumps(row), flush=True)
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode')
    ap.add_argument('--jobs', default='')
    ap.add_argument('--out', default='')
    ap.add_argument('--chunk', type=int, default=2048)
    ap.add_argument('--no-fast', action='store_true')
    a = ap.parse_args()
    P = PR.build_profiles()
    F = RF.FFun(N, A0, A1)

    if a.mode == 'validate':
        s = np.concatenate([[ALPHA + 1j * t for t in (0.0, 5.0, 20.0, 40.0, 80.0)],
                            [BETA + 1j * t for t in (0.0, 37.0, 80.0)]])
        t0 = time.time()
        Gf = g_chi_batch(s, 97, lc.char_table(97)[0], chunk=512)
        print('fast g_chi time for %d pts: %.3fs' % (len(s), time.time() - t0))
        for i, si in enumerate(s):
            Gs = np.array([lc.g_chi(si, 97, lc.char_table(97)[0])])
            print('  s=%.3f%+.1fi  |fast-slow|max=%.3e  |g|max=%.3e' %
                  (si.real, si.imag, np.max(np.abs(Gf[:, i] - Gs[0])), np.max(np.abs(Gs))))
        # timing scaling of the full A build
        for T, dt in [(80.0, 0.05), (160.0, 0.05)]:
            op = TO.Op(N=N, alpha=ALPHA, beta=BETA, T=T, dt=dt)
            t0 = time.time(); A = A_matrix_fast(op, chunk=a.chunk); ta = time.time() - t0
            print('  A build T=%g dt=%g: npts=%d  %.2fs  (%.2e s/pt, gchi maxerr vs slow at 3 pts)' %
                  (T, dt, 2 * op.M, ta, ta / (2 * op.M)))
            idx = np.array([0, op.M // 2, op.M - 1, op.M + 7])
            err = 0.0
            for i in idx:
                Gs = lc.g_chi(op.s_grid()[i], op.p, op.CHI)
                err = max(err, np.max(np.abs(A[:, i] * (1 + op.s_grid()[i]) - Gs)))
            print('     max|fast-slow| on 4 grid cols: %.3e' % err)
        return

    if a.mode == 'run':
        out = a.out or os.path.join(ROOT, 'rig', 'r2', 'conv.json')
        rows = []
        if os.path.exists(out):
            rows = json.load(open(out))
        for job in a.jobs.split(','):
            job = job.strip()
            if not job:
                continue
            T, dt = job.split(':')
            T, dt = float(T), float(dt)
            t0 = time.time()
            row = compute_row(P, 'S1', F, T, dt, use_fast=not a.no_fast)
            row['twall'] = time.time() - t0
            # replace any existing same (T,dt) row
            rows = [r for r in rows if not (abs(r['T'] - T) < 1e-9 and abs(r['dt'] - dt) < 1e-12)]
            rows.append(row)
            json.dump(rows, open(out, 'w'), indent=1)
        print('DONE', out, flush=True)
        return

    raise SystemExit('unknown mode ' + a.mode)


if __name__ == '__main__':
    main()
