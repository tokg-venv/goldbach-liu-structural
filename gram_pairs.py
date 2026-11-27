
import numpy as np, math
from gram_probe import char_matrix
from hurwitz import hurwitz, hurwitz_d
p=97
CHI, js = char_matrix(p); nch=len(js)
av=np.arange(1,p)/p
ts=np.arange(-30,30+1e-9,0.03)
U=np.zeros((nch,2*len(ts)),dtype=complex); c=0
for sig in (0.06,0.125):
    for t in ts:
        s=complex(0.5+sig,t)
        Z=hurwitz(s,av); Zd=hurwitz_d(s,av)
        L=(p**(-s))*(CHI@Z); Lp=(p**(-s))*(CHI@Zd)-math.log(p)*L
        U[:,c]=(Lp/L)/(1+0.5+sig+1j*t); c+=1
G=(U*0.03)@U.conj().T
d=np.diag(G).real
# top off-diagonal pairs by |G_ij|/sqrt(d_i d_j)
C=np.abs(G)/np.sqrt(np.outer(d,d))
np.fill_diagonal(C,0)
idx=np.dstack(np.unravel_index(np.argsort(-C,axis=None), C.shape))[0]
seen=set(); out=[]
for i,j in idx:
    k=(min(i,j),max(i,j))
    if k in seen: continue
    seen.add(k); out.append((C[i,j],js[i],js[j],i,j))
    if len(out)>=10: break
print("p=97: top off-diagonal correlations |G_ij|/sqrt(d_i d_j):")
for r in out: print("   corr=%.3f  j=(%d,%d)  conj? %s   diag=(%.1f,%.1f)"%(r[0],r[1],r[2], (r[1]+r[2])%(p-1)==0, d[r[3]],d[r[4]]))
print("diag: mean %.1f  max %.1f  min %.1f"%(d.mean(),d.max(),d.min()))
print("off |G| : mean %.2f  max %.2f"%( (np.abs(G)-np.diag(d)).sum()/(nch*(nch-1)), np.abs(G-np.diag(d)).max()))
