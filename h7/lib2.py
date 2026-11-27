"""h7/lib2.py -- h5 恒等式的参数化版本: 可调 b_f(=R/N), a_g, b_g, 网格密度.
与 h5/lib.py 的差别:
 1) delta_N 修正: h5 的 S_sing 对 N=30030 等复合数漏掉最大素因子 => delta 偏小 2.3%.
    这里先剥掉 2 再试除, 并用 ll_core.S_ser 对拍 (验收: delta_N(30030)=0.4323102395875476).
 2) b_f 可调: R = bf*N 的整数节点上界; a_g = bf + 2/N (支撑分离); Kmax=ceil(bf+bg)-1.
 3) psi 细网格半宽 half 可调 (= b_f + 1/N), 粗网格密度可调.
"""
import numpy as np, math, json, sys
from scipy.linalg import cholesky_banded, solve_banded
from scipy.sparse import coo_matrix

C2 = 0.6601618158468696

def S_sing(N):
    s = 2.0*C2; x = int(N)
    while x % 2 == 0: x //= 2
    p = 3
    while p*p <= x:
        if x % p == 0:
            s *= (p-1.0)/(p-2.0)
            while x % p == 0: x //= p
        p += 2
    if x > 2: s *= (x-1.0)/(x-2.0)
    return s

def delta_N(N): return math.sqrt(S_sing(N)/N)*math.log(N)**1.5

def sieve_Lambda(n):
    n = int(n); spf = np.arange(n+1, dtype=np.int64)
    for i in range(2, int(n**0.5)+1):
        if spf[i] == i:
            for j in range(i*i, n+1, i):
                if spf[j] == j: spf[j] = i
    Lam = np.zeros(n+1)
    for i in range(2, n+1):
        p = int(spf[i]); x = i
        while x % p == 0: x //= p
        if x == 1: Lam[i] = math.log(p)
    return Lam

def b_nodes(N, R):
    nodes = list(np.array([0.10,0.20,0.35,0.50,0.70]))
    nodes += list(np.arange(1.0, 20.0+1e-9, 0.5))
    nodes += list(np.arange(21.0, R+1e-9, 1.0))
    return np.array([x for x in nodes if x <= R], float)

def make_bn(N, R):
    base = b_nodes(N, R)
    ex = [np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95]),
          np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    ex = [e for e in ex if e.max() < R]
    return np.unique(np.concatenate([base]+ex))

def make_psi_nodes(a_g, b_g, ints, fine=4001, coarse=161, half=0.1):
    pts = list(np.linspace(a_g, b_g, coarse))
    for k in ints:
        lo = max(a_g, k-half); hi = min(b_g, k+half)
        if hi > lo: pts += list(np.linspace(lo, hi, fine))
    return np.unique(np.array(pts))

def dof_map(nodes):
    n = len(nodes); dof = -np.ones(n, dtype=int); dof[1:n-1] = np.arange(n-2); return dof

def kappa_fun(m,N,al,be): return m**(2*al)/(1.0+m**(-2*(be-al)))
def W_fun(u,N,al,be):
    Nu = N*u; D = be-al
    return Nu**(2*al)/(1.0+Nu**(-2*D))*u**3

def build_Mb(nodes,N,al,be,ngq=8):
    dof = dof_map(nodes); nd = len(nodes)-2; ab = np.zeros((2,nd))
    xg,wg = np.polynomial.legendre.leggauss(ngq); c = 1.0/(2*math.pi*N)
    for e in range(len(nodes)-1):
        h = nodes[e+1]-nodes[e]; t = (xg+1.0)/2.0
        m = nodes[e]+h*t; wt = h*wg/2.0
        kap = kappa_fun(m,N,al,be)
        v0 = (1.0-t)/2.0+m/h; v1 = t/2.0-m/h
        m00 = c*np.sum(wt*kap*v0*v0); m11 = c*np.sum(wt*kap*v1*v1); m01 = c*np.sum(wt*kap*v0*v1)
        i0,i1 = dof[e],dof[e+1]
        if i0 >= 0: ab[0,i0] += m00
        if i1 >= 0: ab[0,i1] += m11
        if i0 >= 0 and i1 >= 0: ab[1,i0] = m01
    return ab,dof

def build_Mg(un,N,al,be,ngq=8):
    dof = dof_map(un); nd = len(un)-2; ab = np.zeros((2,nd))
    xg,wg = np.polynomial.legendre.leggauss(ngq)
    for e in range(len(un)-1):
        h = un[e+1]-un[e]; t = (xg+1.0)/2.0
        u = un[e]+h*t; wt = h*wg/2.0
        s = np.sum(wt*W_fun(u,N,al,be))/(2*math.pi*h*h)
        i0,i1 = dof[e],dof[e+1]
        if i0 >= 0: ab[0,i0] += s
        if i1 >= 0: ab[0,i1] += s
        if i0 >= 0 and i1 >= 0: ab[1,i0] = -s
    return ab,dof

def pweights(nodes,dof,p):
    n = len(nodes); j = int(np.searchsorted(nodes,p))-1
    j = min(max(j,0),n-2); h = nodes[j+1]-nodes[j]; t = (p-nodes[j])/h
    out = []
    if dof[j] >= 0: out.append((dof[j],1.0-t))
    if dof[j+1] >= 0: out.append((dof[j+1],t))
    return out

def build_C_new(N, nodes_b, un, Lam, ag, bg, Kmax, ngq=3, bf=None):
    dof_b = dof_map(nodes_b); dof_g = dof_map(un)
    nb = len(nodes_b)-2; ng = len(un)-2; R = nodes_b[-1]
    rowsAr=[];colsAr=[];valsAr=[]
    Lmax = int(math.floor(bg))+2
    for m in range(2,int(R)+1):
        if math.gcd(m,N) != 1: continue
        lm = Lam[m]
        if lm == 0.0: continue
        i = int(np.searchsorted(nodes_b,float(m)))
        if i >= len(nodes_b) or abs(nodes_b[i]-m) > 1e-9: continue
        ib = dof_b[i]
        if ib < 0: continue
        for l in range(1, Lmax+1):
            n = m + l*N
            if n > bg*N: break
            if n < ag*N: continue
            ln = Lam[n]
            if ln == 0.0: continue
            u = n/N; gam = lm*ln*math.sqrt(u)/N
            for j,w in pweights(un,dof_g,u):
                rowsAr.append(ib); colsAr.append(j); valsAr.append(gam*w)
        for l in range(1, Lmax+2):
            n = l*N - m
            if n <= 0: continue
            if n > bg*N: break
            if n < ag*N: continue
            ln = Lam[n]
            if ln == 0.0: continue
            u = n/N; gam = -lm*ln*math.sqrt(u)/N
            for j,w in pweights(un,dof_g,u):
                rowsAr.append(ib); colsAr.append(j); valsAr.append(gam*w)
    Car = coo_matrix((valsAr,(rowsAr,colsAr)),shape=(nb,ng)).tocsr()
    rowsM=[];colsM=[];valsM=[]
    xg,wg = np.polynomial.legendre.leggauss(ngq)
    for k in range(1, Kmax+1):
        Sk = S_sing(k*N); coef = -Sk/N
        for e in range(len(nodes_b)-1):
            h = nodes_b[e+1]-nodes_b[e]; t = (xg+1.0)/2.0
            w = nodes_b[e]+h*t; wt = h*wg/2.0
            for q in range(ngq):
                base = coef*wt[q]
                bw = [(dof_b[e],1.0-t[q]),(dof_b[e+1],t[q])]
                for jb,wb in bw:
                    if jb < 0 or wb == 0.0: continue
                    for u,sgn in ((k + w[q]/N, 1.0), (k - w[q]/N, -1.0)):
                        if u <= ag or u >= bg: continue
                        v = base*wb*sgn*math.sqrt(u)
                        for jg,wg_ in pweights(un,dof_g,u):
                            rowsM.append(jb); colsM.append(jg); valsM.append(v*wg_)
    Cmd = coo_matrix((valsM,(rowsM,colsM)),shape=(nb,ng)).tocsr()
    return Car, Cmd

def band_L(ab):
    L = cholesky_banded(ab,lower=True)
    LT = np.vstack([np.concatenate([[0.0],L[1][:-1]]), L[0]])
    return L,LT
def band_solve(ab,x):
    L,LT = band_L(ab)
    y = solve_banded((1,0),L,x); return solve_banded((0,1),LT,y)
def band_mv(ab,x):
    if x.ndim == 1:
        y = ab[0]*x; y[:-1] += ab[1][:-1]*x[1:]; y[1:] += ab[1][:-1]*x[:-1]; return y
    y = ab[0][:,None]*x; y[:-1,:] += ab[1][:-1,None]*x[1:,:]; y[1:,:] += ab[1][:-1,None]*x[:-1,:]; return y

def joint_sup(C,Mb_ab,Mg_ab,k=6,iters=400,seed=0,tol=1e-12):
    nb,ng = C.shape; Ct = C.T.tocsr()
    Lb,LbT = band_L(Mb_ab); Lg,LgT = band_L(Mg_ab)
    def Mb_inv(x): return solve_banded((0,1),LbT,solve_banded((1,0),Lb,x))
    def Mg_inv(x): return solve_banded((0,1),LgT,solve_banded((1,0),Lg,x))
    def orth(Y):
        Bm = Y.T@Mg_inv(Y); Lc = np.linalg.cholesky(0.5*(Bm+Bm.T))
        return np.linalg.solve(Lc,Y.T).T
    rng = np.random.default_rng(seed)
    Q = orth(rng.standard_normal((ng,k)))
    lam = None; lam_old = None
    for it in range(iters):
        V = Mb_inv(C@Q); Z0 = Ct@V; Y = Mg_inv(Z0)
        Bm = Z0.T@Y; Lc = np.linalg.cholesky(0.5*(Bm+Bm.T)); Qn = np.linalg.solve(Lc,Y.T).T
        Vn = Mb_inv(C@Qn); Zn = Ct@Vn
        T = Qn.T@Zn; lam = np.linalg.eigvalsh(0.5*(T+T.T)); Q = Qn
        if lam_old is not None and np.max(np.abs(lam-lam_old)) < tol*max(1.0,abs(lam[-1])):
            break
        lam_old = lam.copy()
    lam,V = np.linalg.eigh(0.5*(T+T.T))
    return lam,Q@V,it+1
