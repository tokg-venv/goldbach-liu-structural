"""
routea/verify_thm71.py -- numerical verification of Li-Liu Theorem 7.1 (residual identity), N=194.

Since <P_N v_N, v_N> = P(N) EXACTLY (route-a, see report.md), Theorem 7.1 is equivalent to the
single scalar identity

    <D_N v_N, v_N> + <K_N v_N, v_N>  =  D(N) - c_phi * S(N)          (*)

computed on the two boundary lines Gamma_N = (alpha+iR) U (beta+iR).

Numerical stability of the K part: K_-(s,zbar) = Gamma(1/2-s)Gamma(w)/Gamma(1/2+zbar)
   + Gamma(1/2-zbar)Gamma(w)/Gamma(1/2+s) - Gamma(1/2-s)Gamma(1/2-zbar)/Gamma(1-w),  w=s+zbar.
Naive evaluation has factors of size exp(+- pi|t-u|/2) which overflow / destroy FFT accuracy.
Use reflection formulas
   1/Gamma(1/2+z) = Gamma(1/2-z) cos(pi z)/pi,   1/Gamma(1-w) = Gamma(w) sin(pi w)/pi
so that, with  a=G(1/2-s), b=a cos(pi s), c=a sin(pi s),  A=G(1/2-zbar), B=A cos(pi zbar), C=A sin(pi zbar),
   Gamma(w) K_- = (1/pi) [ a*B + A*b - c*B - b*C ]      (all entries O(1))
and the K contribution is  -(dt^2/pi) sum_m H[m] * ( corr(aVs,Bwz) + corr(bVs,Awz)
                                                    - corr(cVs,Bwz) - corr(bVs,Cwz) ),  H[m]=A(w_m)Gamma(w_m).
"""
import sys, os, math, time, json, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ll_core as L
import fastzeta as FZ
import toperator as TOP
from riesz import v_eval, c_phi, G_arith, sigma_ser
from scipy.special import gamma as Gamma
from scipy.signal import fftconvolve

PI = math.pi

# ---------- exact arithmetic quantities ----------
def _Lam(n):
    m, q, e = int(n), 2, 0
    while q*q <= m:
        if m % q == 0:
            while m % q == 0: m //= q; e += 1
            break
        q += 1
    if e == 0 and n > 1: return float(math.log(n))
    if m == 1: return float(math.log(q))
    return 0.0

def arithmetic(N, kind="sin4"):
    """exact P(N), D(N), G(N), c_phi, S(N), and the target of (*)."""
    from riesz import phi
    p = N//2
    CHI, js = L.char_table(p); phiN = float(p-1)
    ns = [n for n in range(1, N) if 1/3 < n/N < 2/3]
    Pchi = np.zeros(len(js), dtype=complex); Ds = 0.0
    for n in ns:
        lam = _Lam(n)
        if lam == 0: continue
        r = n % p
        if r == 0: continue                      # chi(n) = 0
        Pchi += lam*CHI[:, r-1]*phi(np.array([n/N]), kind)[0]
        if n % 2 == 1: Ds += lam**2*phi(np.array([n/N]), kind)[0]**2
    Pchi /= math.sqrt(N)
    Pn = (2.0/phiN)*float(np.sum(np.abs(Pchi)**2))
    Dn = Ds/N
    S = sigma_ser(N); c = c_phi(kind); G = G_arith(N, kind)
    return dict(P=Pn, D=Dn, S=S, cphi=c, G=G, DminuscS=Dn-c*S,
                target=c*S-G, check_DP=abs(Dn-Pn-G))

# ---------- one (x,y) block of <D>+<K> ----------
def _xcorr(g, f):
    return fftconvolve(g, f[::-1], mode="full")

def block_DK(N, x, y, t, dt, vs_x, vs_y, SN, cache):
    """returns (<D>_arith, <K>_arith) for this boundary pair."""
    Ngt = len(t)
    mm = np.arange(-(Ngt-1), Ngt); mdt = mm*dt
    s = x + 1j*t; zbar = y - 1j*t
    Vs = np.conj(vs_x)/(1+s)          # conj(v(s))/(1+s)
    wz = vs_y/(1+zbar)                # v(z)/(1+zbar)
    c = x+y; key = round(c, 12)
    if key not in cache:
        w = c + 1j*mdt
        ent = dict(w=w)
        ent["D"] = FZ.D_arr(w, N)
        ent["H"] = TOP.A_of_w(w, SN, N)*Gamma(w)      # A(w) Gamma(w), bounded
        cache[key] = ent
    ent = cache[key]
    Darr = ent["D"]
    aD = dt*dt*np.real(np.sum(Darr*_xcorr(Vs, wz)))
    # stable K
    a = Gamma(0.5-s); b = a*np.cos(PI*s); cc_ = a*np.sin(PI*s)
    A_ = Gamma(0.5-zbar); B_ = A_*np.cos(PI*zbar); C_ = A_*np.sin(PI*zbar)
    H = ent["H"]
    br = (_xcorr(a*Vs, B_*wz) + _xcorr(b*Vs, A_*wz)
          - _xcorr(cc_*Vs, B_*wz) - _xcorr(b*Vs, C_*wz))
    aK = dt*dt*np.real(np.sum(H*br))/PI
    return aD, aK

# ---------- driver ----------
def run(N=194, alpha=0.06, beta=0.125, kind="sin4", T=20.0, Nt=None, dt=0.02, verbose=True):
    if Nt is None: Nt = int(round(2*T/dt))+1
    t, dtact = TOP.make_grid(T, Nt)
    vs = {x: v_eval(x+1j*t, N, alpha, beta, kind) for x in (alpha, beta)}
    SN = L.S_ser(N)
    cache = {}
    totD = totK = 0.0
    for x in (alpha, beta):
        for y in (alpha, beta):
            aD, aK = block_DK(N, x, y, t, dtact, vs[x], vs[y], SN, cache)
            totD += aD; totK += aK
    return dict(D=totD, K=totK, DK=totD+totK, T=T, Nt=Nt, dt=dtact, alpha=alpha)

# ---------- stable direct K part (chunked, no FFT) ----------
def block_K_direct(N, x, y, t, dt, vs_x, vs_y, SN, cache, chunk=128):
    """<K>_arith = dt^2 * sum_ij K_N(s_i, conj(z_j)) Vs_i wz_j, computed pair-by-pair.
    Every per-pair product is bounded: |A(w)Gamma(w)Gamma(1/2-s)/Gamma(1/2+zbar)| <= C.
    (FFT convolution is NOT usable: it sums products with mixed exp(+-pi|t|/2) magnitudes.)"""
    Ngt = len(t)
    s = x + 1j*t; zbar = y - 1j*t
    Vs = np.conj(vs_x)/(1+s); wz = vs_y/(1+zbar)
    Gms = Gamma(0.5-s)          # Gamma(1/2-s)      (small at large |t|)
    Gps = Gamma(0.5+s)
    Gpz = Gamma(0.5+zbar); Gmz = Gamma(0.5-zbar)
    c = x+y; key = round(c, 12)
    if key not in cache:
        w = c + 1j*(np.arange(-(Ngt-1), Ngt)*dt)
        Aw = TOP.A_of_w(w, SN, N)
        ent = dict(w=w, H=Aw*Gamma(w), H3=Aw/Gamma(1-w))   # Gamma(1-w) never 0
        cache[key] = ent
    ent = cache[key]
    H = ent["H"]; H3 = ent["H3"]
    idx = np.arange(Ngt)
    # per-index factors (each factor is a single Gamma ratio, magnitude <= ~e^{pi T})
    col1 = wz/Gpz                    # 1/Gamma(1/2+zbar) * wz
    row1 = Gms*Vs                    # Gamma(1/2-s) * Vs
    col2 = Gmz*wz                    # Gamma(1/2-zbar) * wz
    row2 = Vs/Gps                    # Vs / Gamma(1/2+s)
    col3 = Gmz*wz
    row3 = Gms*Vs
    tot = 0.0
    for b in range(0, Ngt, chunk):
        ii = idx[b:b+chunk]
        midx = ii[:, None] - idx[None, :]          # i - j
        gather = midx + (Ngt-1)
        Hc = H[gather]; H3c = H3[gather]
        e = (Hc*(row1[ii, None]*col1[None, :])
             + Hc*(row2[ii, None]*col2[None, :])
             - H3c*(row3[ii, None]*col3[None, :]))
        tot += np.sum(e)
    return dt*dt*np.real(tot)

def run_Kdirect(N=194, alpha=0.06, beta=0.125, kind="sin4", T=20.0, dt=0.02, verbose=True):
    Nt = int(round(2*T/dt))+1
    t, dtact = TOP.make_grid(T, Nt)
    vs = {x: v_eval(x+1j*t, N, alpha, beta, kind) for x in (alpha, beta)}
    SN = L.S_ser(N); cache = {}
    totD = totK = 0.0
    for x in (alpha, beta):
        for y in (alpha, beta):
            Ngt = len(t); mm = np.arange(-(Ngt-1), Ngt); mdt = mm*dtact
            s = x + 1j*t; zbar = y - 1j*t
            Vs = np.conj(vs[x])/(1+s); wz = vs[y]/(1+zbar)
            c = x+y; key = round(c, 12)
            if ("D", key) not in cache:
                cache[("D", key)] = FZ.D_arr(c + 1j*mdt, N)
            totD += dtact*dtact*np.real(np.sum(cache[("D", key)]*_xcorr(Vs, wz)))
            totK += block_K_direct(N, x, y, t, dtact, vs[x], vs[y], SN, cache)
    return dict(D=totD, K=totK, DK=totD+totK, T=T, Nt=Nt, dt=dtact, alpha=alpha)

if __name__ == "__main__":
    ar = arithmetic(194, "sin4")
    print("exact arithmetic (N=194, phi=sin4):")
    for k, v in ar.items(): print(f"   {k:10s} = {v:.12f}")
    print("\n(*) target: <D>+<K> must equal D(N)-c_phi S(N) = %.10f\n" % ar["DminuscS"])
    for T in [float(x) for x in (sys.argv[1:] or ["8","10"])]:
        t0 = time.time()
        r = run(T=T, dt=0.02)
        print(f"alpha=0.06 T={T:4.1f} Nt={r['Nt']:5d} dt={r['dt']:.3f} | <D>={r['D']:+.8f} <K>={r['K']:+.8f} "
              f"DK={r['DK']:+.10f}  target={ar['DminuscS']:+.10f}  rel={(r['DK']-ar['DminuscS'])/ar['DminuscS']:+.2e} [{time.time()-t0:.0f}s]", flush=True)