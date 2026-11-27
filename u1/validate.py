"""u1/validate.py -- validation of the general-N extension (u1/genchar.py).

A. unit-set sanity (all even N)
B. explicit character matrix: orthogonality + multiplicativity + chi(-1)=-1
C. independent L'/L check for 4|N via mpmath.dirichlet (full period-N sequence)
D. end-to-end ||T_N|| comparison general build_M vs scan2p.build_M for N=2 (mod 4)
"""
import sys, os, math, time
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "r", "n")]:
    sys.path.insert(0, d)
import ll_core as LC, scan2p as SC, mpmath as mp, genchar as GC
mp.mp.dps = 30

def is_unit(a, N): return math.gcd(int(a), N) == 1

def phi_of(N):
    n=N; out=N; d=2
    while d*d<=n:
        if n%d==0:
            while n%d==0: n//=d
            out=out//d*(d-1)
        d+=1 if d==2 else 2
    if n>1: out=out//n*(n-1)
    return out

def units_list(N):
    return np.array([a for a in range(1,N) if is_unit(a,N)], dtype=np.int64)

def char_matrix(N):
    """full character table CH[k,a] for ALL characters of (Z/N)^* (chi_k(a)), plus odd mask."""
    dims, shift, odd_mask, phiN, meta = GC.general_char_data(N)
    A = np.rint(shift * N).astype(np.int64)
    units = units_list(N)
    order = np.argsort(A)
    assert np.array_equal(np.sort(A), units), ("unit set mismatch", N)
    CH = np.empty((phiN, phiN), dtype=np.complex128)
    for a_idx, a in enumerate(A):
        x = np.zeros(dims, dtype=np.complex128)
        # index of residue a in the group array: invert flattening
        flat = int(np.argmax(A == a))
        x.ravel()[flat] = 1.0
        CH[:, a_idx] = phiN * np.fft.ifftn(x.reshape(dims)).ravel()
    return dims, A, units, CH, odd_mask, phiN

def check_units(N):
    dims, shift, odd_mask, phiN, meta = GC.general_char_data(N)
    A = np.rint(shift * N).astype(np.int64)
    ok = True
    if phiN != phi_of(N): ok = False; print("  FAIL phiN", N, phiN, phi_of(N))
    if len(set(A.tolist())) != phiN: ok = False; print("  FAIL distinct units", N)
    for a in A:
        if math.gcd(int(a), N) != 1: ok=False; print("  FAIL not unit", N, a)
        if a % 2 == 0: ok=False; print("  FAIL even unit", N, a)
    if len(odd_mask) != phiN or odd_mask.sum() != phiN//2:
        ok=False; print("  FAIL odd count", N, odd_mask.sum(), phiN)
    return ok

def check_chars(N, nsample=12, seed=0):
    rng = np.random.default_rng(seed)
    dims, A, units, CH, odd_mask, phiN = char_matrix(N)
    idx = {int(a): i for i, a in enumerate(A)}
    ok = True
    # chi(-1) = -1 on odd chars
    m1 = idx.get(int((-1) % N))
    if m1 is None: ok=False; print("  FAIL -1 not in units", N)
    else:
        bad = np.abs(CH[odd_mask, m1] + 1.0).max()
        if bad > 1e-10: ok=False; print("  FAIL chi(-1)!= -1", N, bad)
        bad0 = np.abs(CH[~odd_mask, m1] - 1.0).max()
        if bad0 > 1e-10: ok=False; print("  FAIL chi(-1)!=+1 for even", N, bad0)
    # multiplicativity on random pairs
    pairs = [(int(rng.choice(A)), int(rng.choice(A))) for _ in range(nsample)]
    err = 0.0
    for a, b in pairs:
        c = (a*b) % N
        if c not in idx: ok=False; print("  FAIL product not unit", N, a, b); continue
        err = max(err, np.abs(CH[:, idx[c]] - CH[:, idx[a]]*CH[:, idx[b]]).max())
    if err > 1e-8: ok=False; print("  FAIL multiplicativity", N, err)
    # orthogonality over odd chars: sum_{odd} chi(a) conj(chi(b)) = (phi/2)(delta_ab - delta_{a,-b})
    oerr = 0.0
    for a, b in pairs:
        ia, ib = idx[a], idx[b]
        s = np.sum(CH[odd_mask, ia] * np.conj(CH[odd_mask, ib]))
        target = (phiN/2.0) * ((1.0 if a == b else 0.0) - (1.0 if (a + b) % N == 0 else 0.0))
        oerr = max(oerr, abs(s - target)/max(1.0, phiN/2.0))
    if oerr > 1e-8: ok=False; print("  FAIL orthogonality", N, oerr)
    return ok

def _zeta_zd_units(A, N):
    sh = np.ascontiguousarray(A.astype(np.float64)/N)
    LOG, W, LW, Wk = SC.make_hz(sh)
    return LOG, W, LW, Wk

def check_L(N, nsample=3, seed=1):
    """compare g_chi for a few odd chars against mpmath.dirichlet on the full period-N sequence."""
    rng = np.random.default_rng(seed)
    dims, A, units, CH, odd_mask, phiN = char_matrix(N)
    A = np.rint(A).astype(np.int64)
    odd_idx = np.nonzero(odd_mask)[0]
    picks = rng.choice(odd_idx, size=min(nsample, len(odd_idx)), replace=False)
    ss = [0.06 + 1.7j, 0.125 - 0.42j]
    LOG, W, LW, Wk = _zeta_zd_units(A, N)
    err = 0.0
    for k in picks:
        chi = np.zeros(N, dtype=complex)
        for i, a in enumerate(A):
            chi[int(a)] = CH[k, i]
        chiA = np.array([CH[k, i] for i in range(len(A))])
        for s in ss:
            u = 0.5 + s
            Z, Zd = SC.zeta_zd(complex(u), LOG, W, LW, Wk)
            S = np.sum(chiA * Z); Sd = np.sum(chiA * Zd)
            gnum = (Sd - math.log(N)*S)/S
            L = mp.dirichlet(mp.mpc(u), [mp.mpc(v) for v in chi])
            Lp = mp.dirichlet(mp.mpc(u), [mp.mpc(v) for v in chi], 1)
            gref = complex(Lp/L)
            e = abs(gnum - gref)/max(1.0, abs(gref))
            err = max(err, e)
    return err

if __name__ == "__main__":
    print("== A. unit sets ==")
    bad = []
    for N in [2*14983, 2*7001, 29996, 30030, 22050, 12, 20, 36, 100, 196, 300, 392, 8, 16, 32, 64, 128, 256, 1024, 2048, 4096, 8192, 16384, 24576, 24000, 27000]:
        if check_units(N): pass
        else: bad.append(N)
    print("   unit-set failures:", bad)
    print("== B. character tables ==")
    badB = []
    for N in [12, 20, 24, 28, 36, 40, 44, 48, 52, 56, 60, 72, 80, 84, 88, 96, 100, 120, 132, 156, 168, 180, 196, 200, 240, 252, 300, 392, 600, 900, 1200]:
        ok = check_chars(N)
        if not ok: badB.append(N)
        else: print("   N=%5d phi=%4d  OK" % (N, phi_of(N)))
    print("   character-table failures:", badB)
    print("== C. L'/L vs mpmath (4|N) ==")
    for N in [12, 20, 28, 36, 44, 52, 60, 100, 196]:
        t0=time.time(); e = check_L(N, nsample=2)
        print("   N=%5d max rel err=%.2e  %.1fs" % (N, e, time.time()-t0))
    print("== D. end-to-end vs scan2p (N=2 mod 4) ==")
    for N in [2986, 22050, 22054, 26026, 30030]:
        t0=time.time()
        r1 = GC.build_M(N)
        r2 = SC.build_M(N, alpha=1.0/math.log(N), T=SC.T, dt=SC.DT)
        print("   N=%6d general=%.7f scan2p=%.7f rel=%.2e  c=%.5f  [%.1fs]" % (
            N, r1["norm"], r2["norm"], abs(r1["norm"]-r2["norm"])/r2["norm"], r1["norm"]/r1["delta"], time.time()-t0), flush=True)
