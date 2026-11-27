
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS=[2986,4006,10006,14002,22054,30030]; OUT=os.path.join(ROOT,"s4","data")
def load(N):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt0.1_T10.npz"%N)); return {k:z[k] for k in z.files}
def basis(ts,alpha,beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2,2*np.pi*k/L,2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi); nrm=np.sqrt(nt*(Ea**2+Eb**2)); ph=np.exp(1j*np.outer(xi,ts))
    B=np.zeros((2*nt,nt),dtype=complex); B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi
rows={}
for N in NS:
    d=load(N); ts=d['ts']; dt=0.1; B,xi=basis(ts,float(d['alpha']),float(d['beta']))
    Fr={}
    for tag,X in [("T",d['E']),("P",d['P']),("D",-d['Dm']),("K",-d['K'])]:
        M=dt*X/d['den']; M=0.5*(M+M.conj().T); P=B.conj().T@M@B; P=0.5*(P+P.conj().T)
        Fr[tag]=(float(np.linalg.norm(P,'fro')), float(np.linalg.norm(P,2)))
    rows[N]=Fr
    print("N=%5d ||T||_F=%.4f ||P||_F=%.3f ||D||_F=%.3f ||K||_F=%.3f | ratios to T: P=%.2f D=%.2f K=%.2f | opnorm ratio P/T=%.2f"%(
        N, Fr['T'][0], Fr['P'][0], Fr['D'][0], Fr['K'][0], Fr['P'][0]/Fr['T'][0], Fr['D'][0]/Fr['T'][0],
        Fr['K'][0]/Fr['T'][0], Fr['P'][1]/Fr['T'][1]))
cj=json.load(open(os.path.join(OUT,"converge.json")))
ds=[cj['op']['T'][k]['dist'] for k in cj['op']['T']]
cs=[cj['op']['T'][k]['corr'] for k in cj['op']['T']]
print("\nT HS distances: mean=%.3f min=%.3f max=%.3f ; corr mean=%.3f [%.3f,%.3f] ; sqrt2=%.3f"%(
    np.mean(ds), min(ds), max(ds), np.mean(cs), min(cs), max(cs), math.sqrt(2)))
# adjacent pairs
adj=[("2986_4006"),("10006_14002"),("22054_30030")]
print("adjacent:", [(k, round(cj['op']['T'][k]['dist'],3), round(cj['op']['T'][k]['corr'],3)) for k in adj])
print("P mean dist=%.3f D=%.3f K=%.3f ; mean corr P=%.3f D=%.3f K=%.3f"%(
    np.mean([cj['op']['P'][k]['dist'] for k in cj['op']['P']]),
    np.mean([cj['op']['D'][k]['dist'] for k in cj['op']['D']]),
    np.mean([cj['op']['K'][k]['dist'] for k in cj['op']['K']]),
    np.mean([cj['op']['P'][k]['corr'] for k in cj['op']['P']]),
    np.mean([cj['op']['D'][k]['corr'] for k in cj['op']['D']]),
    np.mean([cj['op']['K'][k]['corr'] for k in cj['op']['K']])))
