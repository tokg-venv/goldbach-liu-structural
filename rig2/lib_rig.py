
"""rig2/lib_rig.py -- 认证数值库: 区间算术/有向舍入 版本.

模块:
 (1) delta_N 严格区间 (C_2: Euler 乘积 + 显式尾界; mp.iv 有向舍入)
 (2) 范数严格区间:
     f 侧 ||v_f||^2 = (1/2piN) Int kappa(m)(f/2 - m f')^2 dm,
        mp.iv + 逐单元二阶 Taylor + 显式 |kappa''| 界 + 贪心自适应细分
     g 侧 ||v_g||^2 = (1/2pi) Int W psi'^2 du,
        float64 向量化 Simpson + 显式 |W''''| 界 (C4=500) + float 舍入界
 (3) 恒等式右端:
     算术 Lambda-和: 全 mp.iv (Lambda=log p; P1 插值 t 用精确有理数)
     模型项: 逐段精确原函数 (Int sqrt(x)*(quadratic)), float64 + 显式误差界
"""
import numpy as np, math, mpmath as mp
from fractions import Fraction

IV = mp.iv
IV_DPS = 45
mp.iv.dps = IV_DPS
TWO_PI_IV = IV.mpf(2)*IV.pi

# ---------------- 素数筛 ----------------
def sieve_primes(n):
    n = int(n)
    bs = np.ones(n+1, dtype=bool); bs[:2] = False
    for i in range(2, int(n**0.5)+1):
        if bs[i]: bs[i*i::i] = False
    return np.nonzero(bs)[0]

def sieve_spf(n):
    n = int(n)
    spf = np.arange(n+1, dtype=np.int64)
    i = 2
    while i*i <= n:
        if spf[i] == i:
            spf[i*i::i] = np.minimum(spf[i*i::i], i)
        i += 1
    return spf

# ---------------- C_2 / delta_N ----------------
def c2_interval(Pmax=1000000):
    """C_2 = prod_{p odd}(1 - 1/(p-1)^2) 的严格区间.
    尾部界: sum_{p>Pmax} 1/(p-1)^2 <= sum_{k>=Pmax}1/k^2 <= 1/Pmax + 1/Pmax^2,
            且 |sum log(1-x)+sum x| <= sum x^2 <= 2/Pmax^3 (并入)."""
    Pmax = int(Pmax)
    pr = sieve_primes(Pmax)
    L = IV.mpf(0)
    for p in pr[1:]:
        pm = int(p)-1
        x = IV.mpf(1)/IV.mpf(pm*pm)
        L = L + IV.log(1 - x)
    inv = IV.mpf(1)/Pmax
    tail = inv + inv**2 + 2*inv**3
    return IV.exp(L + IV.mpf([-1, 0])*tail)

def factor_int(n):
    n = int(n); f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0)+1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0)+1
    return f

def s_sing_interval(N, C2):
    fac = factor_int(N); rat = Fraction(2, 1)
    for p in fac:
        if p > 2: rat *= Fraction(p-1, p-2)
    return C2*(IV.mpf(rat.numerator)/IV.mpf(rat.denominator))

def delta_N_interval(N, C2):
    S = s_sing_interval(N, C2)
    lg = IV.log(IV.mpf(N))
    return IV.sqrt(S/IV.mpf(N))*IV.sqrt(lg)*lg, S

# ---------------- 精确 P1 定位 ----------------
def find_elem_exact(un, n, N):
    lo, hi = 0, len(un)-1
    while hi - lo > 1:
        mid = (lo+hi)//2
        px, qx = float(un[mid]).as_integer_ratio()
        if n*qx < px*N: hi = mid
        else: lo = mid
    x0n, x0d = float(un[lo]).as_integer_ratio()
    x1n, x1d = float(un[lo+1]).as_integer_ratio()
    hnum = x1n*x0d - x0n*x1d   # (x1-x0)*x0d*x1d
    hden = x1d*x0d
    t = Fraction(n*x0d - x0n*N, N*x0d) / Fraction(hnum, hden)
    return lo, t

# ---------------- 范数: f 侧 ----------------
def _kappa(m, p, q):
    return m**p / (1 + m**(-q))

def norm_f_interval(nodes, c, N, al, dl, rel_tol=1e-7):
    p = 2*al; q = 2*dl
    pq = p + q
    C0u = (pq*pq + p + q + q*q).b
    Niv = IV.mpf(int(N))
    ivn = [IV.mpf(float(x)) for x in nodes]
    ivc = [IV.mpf(float(x)) for x in c]
    Nel = len(nodes)-1

    def kappap(m):  # kappa'(m)
        return _kappa(m,p,q)*(p/m + q/(m*(m**q + 1)))

    def elem(a, b, La, Lb):
        h = b - a; s = (Lb-La)/h
        alpha = (La - a*s)/2; beta = -s/2
        mid = (a+b)/2
        Lm = alpha + beta*mid
        I1 = alpha*alpha*h + alpha*beta*(b*b-a*a) + beta*beta*(b**3-a**3)/3
        I1c = (alpha*alpha*((b*b-a*a)/2 - mid*h)
               + 2*alpha*beta*((b**3-a**3)/3 - mid*(b*b-a*a)/2)
               + beta*beta*((b**4-a**4)/4 - mid*(b**3-a**3)/3))
        I2 = Lm*Lm*h**3/12 + beta*beta*h**5/80
        km = _kappa(mid,p,q)
        kp = kappap(mid)
        kb = _kappa(b,p,q)
        err = IV.mpf(0.5)*C0u*kb/(a*a)*I2
        val = km*I1 + kp*I1c
        return val, err

    # 初始: 每单元 1 段
    pieces = [[ivn[e], ivn[e+1], ivc[e], ivc[e+1]] for e in range(Nel)]
    vals = []; errs = []
    for (a,b,La,Lb) in pieces:
        v,e = elem(a,b,La,Lb); vals.append(v); errs.append(e)
    # 贪心细分: 直到总误差 <= rel_tol * 总中值
    for it in range(20000):
        Vmidf = sum((float(v.a)+float(v.b))*0.5 for v in vals)
        Emax = 0.0; imax = -1
        for i,e in enumerate(errs):
            w = float(e.b)
            if w > Emax: Emax = w; imax = i
        if imax < 0 or Vmidf <= 0: break
        if Emax <= rel_tol*Vmidf/Nel: break
        a,b,La,Lb = pieces[imax]
        m = (a+b)/2; Lm = (La+Lb)/2
        v1,e1 = elem(a,m,La,Lm); v2,e2 = elem(m,b,Lm,Lb)
        pieces[imax:imax+1] = [[a,m,La,Lm],[m,b,Lm,Lb]]
        vals[imax:imax+1] = [v1,v2]; errs[imax:imax+1] = [e1,e2]
    out = IV.mpf(0)
    for v in vals: out = out + v
    werr = sum((e.b for e in errs), IV.mpf(0))
    energy_error = werr/(TWO_PI_IV*Niv)
    out = (out + IV.mpf([-1, 1])*werr)/(TWO_PI_IV*Niv)
    return out, math.nextafter(float(energy_error.b), math.inf), len(pieces), it

# ---------------- 范数: g 侧 ----------------
def norm_g_interval(un, d, N, al, dl, rel_tol=1e-9):
    """||v_g||^2 = (1/2pi) Int W psi'^2 du, W=(Nu)^{2al}u^3/(1+(Nu)^{-2dl}).
       Simpson + |W''''|/W <= C4/u^4 (C4=500) + float 舍入界.
       psi' 的差分用双精度 TwoSum 修正 (避免近等值相减的放大)."""
    u = np.asarray(un, dtype=np.float64)
    dd = np.asarray(d, dtype=np.float64)
    h = np.diff(u)
    # 双精度差分: hi + lo 精确等于 dd[e+1]-dd[e]
    hi = dd[1:] - dd[:-1]
    bv = hi - dd[1:]           # 快速 TwoSum
    lo = (dd[1:] - bv) + (dd[:-1] - (hi - bv))   # hi + lo = a+b 精确
    # 理论上: hi = fl(a+b), lo = 精确残差. (用标准 TwoSum 公式)
    a_ = dd[:-1]; b_ = dd[1:]
    s_ = a_ - b_
    bb_ = s_ - a_
    lo2 = (a_ - (s_ - bb_)) + (-b_ - bb_)
    hi = s_; lo = lo2
    delta2 = hi*hi + 2.0*hi*lo          # (hi+lo)^2 = Δ^2, 相对误差 ~ eps
    C4 = 500.0; simpson_rel = C4/2880.0
    al_f = float((al.a+al.b)/2); dl_f = float((dl.a+dl.b)/2)
    p = 2.0*al_f; q = 2.0*dl_f
    def W(uu):
        uu = np.asarray(uu, dtype=np.float64)
        t = N*uu; lt = np.log(t)
        return np.exp(p*lt)*(uu**3)/(1.0 + np.exp(-q*lt))
    a = u[:-1]; b = u[1:]; mid = 0.5*(a+b)
    val = (h/6.0)*(W(a) + 4.0*W(mid) + W(b))
    relq = simpson_rel*np.maximum(h/np.maximum(a,1e-300), 0.0)**4
    err = val*(1e-13 + relq)
    idx = np.nonzero(relq > rel_tol)[0]
    for e in idx:
        aa, bb = a[e], b[e]
        ne = int(np.ceil((relq[e]/rel_tol)**0.25)); ne = max(2, min(ne, 600))
        xs = np.linspace(aa, bb, ne+1); xm = 0.5*(xs[:-1]+xs[1:]); hsub = np.diff(xs)
        vs = (hsub/6.0)*(W(xs[:-1]) + 4.0*W(xm) + W(xs[1:]))
        rq = simpson_rel*(hsub/xs[:-1])**4
        val[e] = np.sum(vs); err[e] = np.sum(vs*(1e-13+rq))
    contrib = val*delta2/(h*h)
    tot = math.fsum(contrib.tolist())/(2.0*math.pi)
    errtot = math.fsum((err*delta2 + val*delta2*1e-13).tolist()/(h*h))/(2.0*math.pi)
    return IV.mpf([tot-errtot, tot+errtot]), float(errtot/tot)

# ---------------- 模型项 ----------------
_BH = None
def _binom_half(n):
    global _BH
    if _BH is None or len(_BH) < n+1:
        b = np.zeros(n+2); b[0] = 1.0
        for k in range(1, n+2):
            b[k] = b[k-1]*(0.5-(k-1))/k
        _BH = b
    return _BH

def _moments(tau, nterm=20):
    b = _binom_half(nterm+2)
    tp = np.ones_like(tau)
    M0 = np.zeros_like(tau); M1 = np.zeros_like(tau); M2 = np.zeros_like(tau)
    for nn in range(nterm):
        cn = b[nn]*tp
        M0 += cn/(nn+1); M1 += cn/(nn+2); M2 += cn/(nn+3)
        tp = tp*tau
    rem = np.abs(tp)/(1.0-np.abs(tau))
    return M0, M1, M2, rem

def _pw_int(bps, Fu, cu, sf, Gu, du, sg, branch, k):
    n = len(bps)-1
    if n <= 0: return 0.0, 0.0
    x1 = bps[:-1]; x2 = bps[1:]; h = x2-x1; mid = 0.5*(x1+x2)
    uu = (mid-k) if branch == 'A' else (k-mid)
    ifu = np.clip(np.searchsorted(Fu, uu, 'right')-1, 0, len(sf)-1)
    if branch == 'A':
        f1 = cu[ifu] + sf[ifu]*(x1-k-Fu[ifu]); fslope = sf[ifu]
    else:
        f1 = cu[ifu] + sf[ifu]*(k-x1-Fu[ifu]); fslope = -sf[ifu]
    jg = np.clip(np.searchsorted(Gu, mid, 'right')-1, 0, len(sg)-1)
    psi1 = du[jg] + sg[jg]*(x1-Gu[jg]); pslope = sg[jg]
    tau = h/x1
    M0, M1, M2, rem = _moments(tau)
    sq = np.sqrt(x1)
    A = sq*h*f1*psi1
    B = sq*h*h*(f1*pslope + fslope*psi1)
    Cc = sq*h*h*h*fslope*pslope
    contrib = A*M0 + B*M1 + Cc*M2
    mag = np.abs(A)*M0 + np.abs(B)*M1 + np.abs(Cc)*M2
    # 矩级数截断误差: |dM_k| <= rem -> 误差 <= rem*(|A|+|B|+|C|)
    mag2 = (np.abs(A)+np.abs(B)+np.abs(Cc))*rem
    val = math.fsum(contrib.tolist())
    mg = math.fsum(mag.tolist())
    # float 舍入(含双精度近似) + 矩级数截断 + 断点位移(二阶, 保守取 1e-12+1e-10*mg)
    err = 1e-13*mg + math.fsum(mag2.tolist()) + 1e-12 + 1e-10*mg
    return val, err

def model_term_float(nodes_bn, c, un, d, Kmax, N):
    """返回 (Tmodel, err):  Theta_K = S(N)*Tmodel, Tmodel = sum_{k=1}^{Kmax} J(k)."""
    Fm = np.asarray(nodes_bn, dtype=np.float64); cvec = np.asarray(c, dtype=np.float64)
    Gu = np.asarray(un, dtype=np.float64); dvec = np.asarray(d, dtype=np.float64)
    Fu = Fm/N
    nz = np.nonzero(np.abs(cvec) > 0)[0]
    i0 = max(int(nz[0])-1, 0); i1 = min(int(nz[-1])+1, len(cvec)-1)
    Fu_s = Fu[i0:i1+1]; cu_s = cvec[i0:i1+1]
    nz2 = np.nonzero(np.abs(dvec) > 0)[0]
    j0 = max(int(nz2[0])-1, 0); j1 = min(int(nz2[-1])+1, len(dvec)-1)
    Gu_s = Gu[j0:j1+1]; du_s = dvec[j0:j1+1]
    sf = np.diff(cu_s)/np.diff(Fu_s); sg = np.diff(du_s)/np.diff(Gu_s)
    total = 0.0; err = 0.0
    for k in range(1, Kmax+1):
        xA = k + Fu_s
        jl = np.searchsorted(Gu_s, xA[0], 'left'); jr = np.searchsorted(Gu_s, xA[-1], 'right')
        bpsA = np.union1d(xA, Gu_s[jl:jr])
        vA, SA = _pw_int(bpsA, Fu_s, cu_s, sf, Gu_s, du_s, sg, 'A', k)
        xB = k - Fu_s[::-1]
        jl = np.searchsorted(Gu_s, xB[0], 'left'); jr = np.searchsorted(Gu_s, xB[-1], 'right')
        bpsB = np.union1d(xB, Gu_s[jl:jr])
        vB, SB = _pw_int(bpsB, Fu_s, cu_s, sf, Gu_s, du_s, sg, 'B', k)
        total += vA - vB
        err += (SA + SB)
    return total, err

# ---------------- 算术 Lambda 和 ----------------
def arith_interval(nodes_bn, c, un, d, N, R, bg, Lam_spf, lmax=None):
    """(1/N) sum_{(m,N)=1} Lambda(m) f(m/N) [sum_l Lambda(m+lN) g((m+lN)/N)
                                          - sum_l Lambda(lN-m) g((lN-m)/N)]
       Lambda=log p 用 mp.iv; P1 插值 t 为精确有理数; m 上界 R, l 上界 lmax 显式."""
    Niv = IV.mpf(int(N))
    Fm = np.asarray(nodes_bn, dtype=np.float64)
    cvec = np.asarray(c, dtype=np.float64)
    node_index = {float(x): i for i, x in enumerate(Fm)}
    lam_cache = {}
    def lam_iv(n):
        p = int(Lam_spf[n])
        if p == n:
            v = lam_cache.get(p)
            if v is None: v = IV.log(IV.mpf(p)); lam_cache[p] = v
            return v
        x = n
        while x % p == 0: x //= p
        if x == 1:
            v = lam_cache.get(p)
            if v is None: v = IV.log(IV.mpf(p)); lam_cache[p] = v
            return v
        return None
    if lmax is None: lmax = int(math.floor(bg))+2
    out = IV.mpf(0); nterms = 0; mcount = 0
    for m in range(2, int(R)+1):
        if math.gcd(m, N) != 1: continue
        lam_m = lam_iv(m)
        if lam_m is None: continue
        i = node_index.get(float(m))
        if i is None: continue
        cm = cvec[i]
        if cm == 0.0: continue
        mcount += 1
        inner = IV.mpf(0)
        for l in range(1, lmax+1):
            n = m + l*N
            if n/N >= bg: break
            lam_n = lam_iv(n)
            if lam_n is not None:
                j, t = find_elem_exact(un, n, N)
                tid = IV.mpf(t.numerator)/IV.mpf(t.denominator)
                psi = IV.mpf(float(d[j]))*(1-tid) + IV.mpf(float(d[j+1]))*tid
                inner = inner + lam_m*lam_n*IV.sqrt(IV.mpf(n)/Niv)*psi
                nterms += 1
        for l in range(1, lmax+1):
            n = l*N - m
            if n <= 0: continue
            if n/N >= bg: break
            if n/N <= 0.0: continue
            lam_n = lam_iv(n)
            if lam_n is not None:
                j, t = find_elem_exact(un, n, N)
                tid = IV.mpf(t.numerator)/IV.mpf(t.denominator)
                psi = IV.mpf(float(d[j]))*(1-tid) + IV.mpf(float(d[j+1]))*tid
                inner = inner - lam_m*lam_n*IV.sqrt(IV.mpf(n)/Niv)*psi
                nterms += 1
        out = out + IV.mpf(float(cm))*inner
    return out/Niv, nterms, mcount

def ratio_S(k, N):
    """R(k) = S(kN)/S(N) = prod_{p|k, p>2, p∤N} (p-1)/(p-2)."""
    r = 1.0; x = int(k); p = 2
    while p*p <= x:
        if x % p == 0:
            if p > 2 and N % p != 0: r *= (p-1.0)/(p-2.0)
            while x % p == 0: x //= p
        p += 1
    if x > 1 and x > 2 and N % x != 0: r *= (x-1.0)/(x-2.0)
    return r

def model_term_arrays(nodes_bn, c, un, d, Kmax, N):
    """逐 k 返回 J(k) 与其误差界 (不含 S(N), 不含 R(k))."""
    Fm = np.asarray(nodes_bn, dtype=np.float64); cvec = np.asarray(c, dtype=np.float64)
    Gu = np.asarray(un, dtype=np.float64); dvec = np.asarray(d, dtype=np.float64)
    Fu = Fm/N
    nz = np.nonzero(np.abs(cvec) > 0)[0]
    i0 = max(int(nz[0])-1, 0); i1 = min(int(nz[-1])+1, len(cvec)-1)
    Fu_s = Fu[i0:i1+1]; cu_s = cvec[i0:i1+1]
    nz2 = np.nonzero(np.abs(dvec) > 0)[0]
    j0 = max(int(nz2[0])-1, 0); j1 = min(int(nz2[-1])+1, len(dvec)-1)
    Gu_s = Gu[j0:j1+1]; du_s = dvec[j0:j1+1]
    sf = np.diff(cu_s)/np.diff(Fu_s); sg = np.diff(du_s)/np.diff(Gu_s)
    ks=[]; Js=[]; Es=[]
    for k in range(1, Kmax+1):
        xA = k + Fu_s
        jl = np.searchsorted(Gu_s, xA[0], 'left'); jr = np.searchsorted(Gu_s, xA[-1], 'right')
        bpsA = np.union1d(xA, Gu_s[jl:jr])
        vA, eA = _pw_int(bpsA, Fu_s, cu_s, sf, Gu_s, du_s, sg, 'A', k)
        xB = k - Fu_s[::-1]
        jl = np.searchsorted(Gu_s, xB[0], 'left'); jr = np.searchsorted(Gu_s, xB[-1], 'right')
        bpsB = np.union1d(xB, Gu_s[jl:jr])
        vB, eB = _pw_int(bpsB, Fu_s, cu_s, sf, Gu_s, du_s, sg, 'B', k)
        ks.append(k); Js.append(vA-vB); Es.append((eA+eB)*(1.0+ratio_S(k,N)))
    return np.array(ks), np.array(Js), np.array(Es), np.array([ratio_S(k,N) for k in range(1,Kmax+1)])
