"""atk/c/cert2.py -- assemble and independently re-verify the certified lower bounds from cert2_N*.npz.

Certificate logic (all standard operator theory, no spectral assumption):
  For ANY explicit vector x and the discrete operator matrix M (Hermitian, ||M|| = ||T_N||_disc):
      ||T_N||_disc = ||M|| >= ||M x|| / ||x|| .
  Implementation error: if the true discrete matrix is M_true = M + E with ||E||_2 <= ||E||_F,
      ||M_true x||/||x|| >= ||M x||/||x|| - ||E||_F .
  Hence   ||T_N||_disc >= ( ||M x||/||x|| ) - ||E||_F - (fp roundoff).

File cert2_N{N}.npz contains: Aa (grid values of a_chi), G=Aa^H Aa, F0 = M Aa^T, cr (explicit
coefficients, 12 decimal digits), S, S2, component compressions SP/SD/SK, and meta (error norms).
"""
import sys, os, json, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, 'atk', 'c')
Ns = [int(x) for x in sys.argv[1:]] or [194, 262, 382]

def fp_roundoff(n, scale):
    """conservative float64 roundoff budget for the matvec + norm (gamma_n per dot product)."""
    return 32.0*n*2.3e-16*scale

rows = []
for N in Ns:
    f = os.path.join(OUT, f'cert2_N{N}.npz')
    if not os.path.exists(f):
        print('missing', f); continue
    Z = np.load(f, allow_pickle=False)
    meta = json.loads(str(Z['meta']))
    G, S2, F0, cr = Z['G'], Z['S2'], Z['F0'], Z['cr']
    Aa = Z['Aa']
    nch = G.shape[0]
    # --- recompute the certificate bound from the stored data (independent of build-time eigen call)
    nrmx = math.sqrt(float(np.vdot(cr, G @ cr).real))
    nrmTx = float(np.linalg.norm(F0 @ cr))
    bound = nrmTx/nrmx
    # cross check with generalized eigenvalues of (S2,G)
    from scipy.linalg import eigh
    ev, _ = eigh(S2, G)
    bound_proj = math.sqrt(float(ev[-1].real))
    EF, E2 = meta['EF'], meta['E2']
    rnd = fp_roundoff(meta['n'], nrmTx/nrmx + EF)
    cert_1x = bound - EF - rnd
    # safety factor 3 on the two-implementation difference (guards against a shared systematic)
    cert = bound - 3.0*EF - rnd
    # single-character directions (explicit, no eigenvector)
    best1 = None
    for j in range(nch):
        e = np.zeros(nch, dtype=np.complex128); e[j] = 1.0
        b1 = float(np.linalg.norm(F0 @ e)/math.sqrt(float(np.vdot(e, G @ e).real)))
        if best1 is None or b1 > best1[1]:
            best1 = (j, b1)
    row = dict(N=N, p=meta['p'], nch=nch, alpha=meta['alpha'], T=meta['T'], dt=meta['dt'], n=meta['n'],
               M=meta['M'], herm=meta['herm'], dA_rel=meta['dA_rel'],
               K_symbol_change=meta['dK_symbol_change'],
               bound_from_data=bound, bound_proj=bound_proj, bound_rounded=meta['bound_rounded'],
               EF=EF, E2=E2, roundoff=rnd, certified=cert, certified_1x=cert_1x,
               ratio_to_S_threshold=cert/0.30,
               normT=meta['normT_full'],
               rayP=meta['rayP'], rayD=meta['rayD'], rayK=meta['rayK'],
               single_char_best=dict(chi_index=int(best1[0]), bound=float(best1[1])),
               impact_legacy_PN_bug=meta.get('impact'))
    rows.append(row)
    print(f"N={N:4d} nch={nch:3d}  ||M x||/||x||={bound:.9f}  ||E||_F={EF:.2e}  "
          f"roundoff={rnd:.1e}  CERTIFIED >= {cert:.9f}   (full ||T||={meta['normT_full']:.4f}, "
          f"single-char best {best1[1]:.4f})", flush=True)

json.dump(dict(rows=rows, note='certified lower bounds for the discrete paper-caliber operator'),
          open(os.path.join(OUT, 'certificate.json'), 'w'), indent=1)
print('\nwrote certificate.json')
for r in rows:
    print(f"  N={r['N']}: certified ||T_N|| >= {r['certified']:.4f}   [threshold 0.2-0.3]")
