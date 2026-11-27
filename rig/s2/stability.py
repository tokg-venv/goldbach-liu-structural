"""corrected stability of R_prim and Z_paper (correct moduli)."""
import numpy as np, math, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import importlib.util
spec = importlib.util.spec_from_file_location("mcp", os.path.join(os.path.dirname(os.path.abspath(__file__)), "model_cross_p.py"))
mcp = importlib.util.module_from_spec(spec); spec.loader.exec_module(mcp)
import ll_core as L
N=194;p=97;PHI=p-1
rows=[]
for alpha,T in [(0.06,10.0),(0.04,10.0),(0.10,10.0),(0.06,15.0)]:
    gr=mcp.Grid(alpha,T=T); h=mcp.make_h(gr)
    P=mcp.P_prim(gr,h); mp=mcp.model_p(gr,h); mg=mcp.model_p(gr,h,modulus=194)
    Lam=mcp.lam_table(3000); ns=np.arange(2,3001); lam=Lam[2:]
    keep=(lam>0)&(np.gcd(ns,N)==1); nsk,lamk=ns[keep],lam[keep]
    H=mcp.Hv(gr,h,nsk); a=(lamk/np.sqrt(nsk))*H; idx={int(n):i for i,n in enumerate(nsk)}
    Dn=float(np.sum(np.abs(a)**2)); ce=0j; co=0j
    for i,m in enumerate(nsk):
        for k in range(1,17):
            t1=m-k*194
            if t1 in idx: ce+=a[i]*np.conj(a[idx[t1]])
            t2=k*194-m
            if t2 in idx: co+=a[i]*np.conj(a[idx[t2]])
    cross=2*float(ce.real)-float(co.real)
    rows.append(dict(alpha=alpha,dt=gr.dt,T=T,P_prim=P,D_gcd=Dn,cross_gcd=cross,
                     model_gcd=Dn+cross,R_prim=P-mp['model'],R_paper=(Dn+cross)-mp['model'],
                     Z_report=P-Dn,Z_paper=(Dn+cross)-Dn,
                     D_all=mp['D_all'],cross97=mp['model']-mp['D_all']))
print(json.dumps(rows,indent=1,default=float))
json.dump(rows,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'stability.json'),'w'),indent=1,default=float)
