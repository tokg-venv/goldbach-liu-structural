"""h7/direct_check.py -- 直接对拍 h5 恒等式: 用真实算子矩阵 M 算 <T v_g, v_f>, 与 h5 恒等式右端比较.
用法: ./.venv/bin/python h7/direct_check.py N bg [T] [dt]
构造: f(u)=b(Nu) (P1 in m), g(u)=sqrt(u) psi(u) (P1 in u).
  psi_f(tau) = sqrt(u)(f/2 - u f') / (sqrt(2pi) w_H),  u=e^{-tau}/N
  psi_g(tau) = -u^2 psi'(u) / (sqrt(2pi) w_H)     [因 g=sqrt(u)psi => g/2-u g' = -u^{3/2}psi']
  h(sigma+it) = (1/sqrt(2pi)) int e^{sigma tau} psi(tau) e^{i tau t} dtau
范数: ||v||^2 = int |psi|^2 w_H dtau ; 同时用 x^H x (t 网格) 对照.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h4", ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
exec(open(ROOT+'/h5/lib.py').read())
import eig_diag as ED

def node_vals(nodes, dofs): return np.concatenate([[0.0], dofs, [0.0]]).astype(float)

def p1_eval(nodes, vals, x):
    if x < nodes[0] or x > nodes[-1]: return 0.0, 0.0
    j = min(max(int(np.searchsorted(nodes,x))-1,0), len(nodes)-2)
    h = nodes[j+1]-nodes[j]; t = (x-nodes[j])/h
    return vals[j]*(1-t)+vals[j+1]*t, (vals[j+1]-vals[j])/h

def support_f(nodes_b, N):
    return -math.log(nodes_b[-1]), -math.log(nodes_b[0])   # tau in (lo,hi)

def support_g(un, N):
    return -math.log(N*un[-1]), -math.log(N*un[0])

def make_psi_f(nodes_b, bn, N, al, be, taus):
    vals = node_vals(nodes_b, bn)
    out = np.zeros(len(taus))
    for i,tau in enumerate(taus):
        m = math.exp(-tau); u = m/N
        if m < nodes_b[0] or m > nodes_b[-1]: continue
        val, der = p1_eval(nodes_b, vals, m)
        V = math.sqrt(u)*(val/2.0 - m*der)
        wH = math.exp(2*al*tau)+math.exp(2*be*tau)
        out[i] = V/(math.sqrt(2*math.pi)*wH)
    return out

def make_psi_g(un, ps, N, al, be, taus):
    vals = node_vals(un, ps)
    out = np.zeros(len(taus))
    for i,tau in enumerate(taus):
        u = math.exp(-tau)/N
        if u < un[0] or u > un[-1]: continue
        val, der = p1_eval(un, vals, u)
        V = -(u*u)*der
        wH = math.exp(2*al*tau)+math.exp(2*be*tau)
        out[i] = V/(math.sqrt(2*math.pi)*wH)
    return out

def norm_psi(psi, taus, al, be):
    wH = np.exp(2*al*taus)+np.exp(2*be*taus)
    return float(np.trapezoid(np.abs(psi)**2*wH, taus))

def hfun(psi, taus, sigma, ts):
    # h(t) = 1/sqrt(2pi) int e^{sigma tau} psi(tau) e^{i tau t} dtau (trapezoid)
    W = np.exp(sigma*taus)*psi
    E = np.exp(1j*np.outer(ts,taus))
    return (E@W)*(taus[1]-taus[0])/math.sqrt(2*math.pi)

def run(N, bg, T=10.0, dt=0.1, verbose=True):
    al=1.0/math.log(N); be=0.125; ag=0.1005
    bn=make_bn(N); bf=bn[-1]/N
    Kmax=int(math.ceil(bf+bg-1e-12))-1
    un=make_psi_nodes(ag,bg,list(range(1,Kmax+1)),fine=4001,coarse=161)
    Lam=sieve_Lambda(int(bg*N)+10)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
    C=(Car+Cmd).tocsr()
    lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]
    d=Qv[:,0]; c=band_solve(Mb,C@d)
    nf=math.sqrt(float(c@band_mv(Mb,c))); nv=math.sqrt(float(d@band_mv(Mg,d)))
    c=c/nf; d=d/nv
    arith=float(c@(Car@d)); model=float(c@(Cmd@d)); Qid=abs(arith+model)
    # --- direct operator evaluation
    M,ts,_,_=ED.build_T(N,dt,T,be)
    nt=len(ts)
    lo_f,hi_f=support_f(bn,N); lo_g,hi_g=support_g(un,N)
    tf=np.arange(lo_f-0.5,hi_f+0.5,0.01); tg=np.arange(lo_g-0.5,hi_g+0.5,0.01)
    psif=make_psi_f(bn,c,N,al,be,tf); psig=make_psi_g(un,d,N,al,be,tg)
    nf_tau=math.sqrt(norm_psi(psif,tf,al,be)); ng_tau=math.sqrt(norm_psi(psig,tg,al,be))
    hf_a=hfun(psif,tf,al,ts); hf_b=hfun(psif,tf,be,ts)
    hg_a=hfun(psig,tg,al,ts); hg_b=hfun(psig,tg,be,ts)
    xf=np.concatenate([hf_a,hf_b]); xg=np.concatenate([hg_a,hg_b])
    nxf=float(np.linalg.norm(xf)*math.sqrt(dt)); nxg=float(np.linalg.norm(xg)*math.sqrt(dt))
    bil=complex(xg.conj()@(M@xf))
    Qdir=abs(bil)/(nxf*nxg)
    out=dict(N=N,bg=bg,Kmax=Kmax,T=T,dt=dt,
             Q_identity=Qid, arith=arith, model=model,
             norm_f_identity=nf, norm_g_identity=nv,
             norm_f_taugrid=nf_tau, norm_g_taugrid=ng_tau,
             norm_f_tgrid=nxf, norm_g_tgrid=nxg,
             Q_direct=Qdir, bil_abs=abs(bil),
             ratio_identity_direct=(Qid/Qdir if Qdir>0 else None))
    if verbose: print(json.dumps(out,indent=1))
    return out

if __name__=="__main__":
    N=int(sys.argv[1]); bg=float(sys.argv[2])
    T=float(sys.argv[3]) if len(sys.argv)>3 else 10.0
    dt=float(sys.argv[4]) if len(sys.argv)>4 else 0.1
    run(N,bg,T,dt)
