
import numpy as np, math
from hurwitz import hurwitz, hurwitz_d
from gram_probe import char_matrix

def build(p, sigmas, T, dt):
    CHI, js = char_matrix(p); nch=len(js)
    av = np.arange(1,p)/p
    ts = np.arange(-T, T+1e-9, dt)
    U = np.zeros((nch, len(sigmas)*len(ts)), dtype=complex); c=0
    for sig in sigmas:
        for t in ts:
            s=complex(0.5+sig,t)
            Z=hurwitz(s,av); Zd=hurwitz_d(s,av)
            L=(p**(-s))*(CHI@Z); Lp=(p**(-s))*(CHI@Zd)-math.log(p)*L
            U[:,c]=(Lp/L)/(1+0.5+sig+1j*t); c+=1
    return U, js, dt

def stats(p, sigmas=(0.06,0.125), T=30.0, dt=0.03, label=""):
    U, js, dt = build(p, sigmas, T, dt)
    G=(U*dt)@U.conj().T
    ev,V=np.linalg.eigh(G); ev=ev[::-1]; V=V[:,::-1]
    d=np.diag(G).real
    v=V[:,0]; ipr=(np.abs(v)**4).sum()/(np.abs(v)**2).sum()**2
    print(f"{label} p={p} T={T} dt={dt} strip={sigmas}: trG={ev.sum():.1f} lmax={ev[0]:.1f} "
          f"lmax/tr={ev[0]/ev.sum():.3f} IPR(top)={ipr:.3f} ({1/ipr:.1f} chars) "
          f"mean|off|={np.abs(G-np.diag(d)).sum()/(len(js)*(len(js)-1)):.2f} maxdiag={d.max():.1f}")
    return ev, V, G, d, js

ev, V, G, d, js = stats(97, label="[base]")
top=np.argsort(-np.abs(V[:,0]))[:8]
print("  top weights |v_j|:", np.round(np.abs(V[top,0]),3), " j=", [js[i] for i in top], " diag=", np.round(d[top],1))
print("  eigvals 1-6:", np.round(ev[:6],1))
