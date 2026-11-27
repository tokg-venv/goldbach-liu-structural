
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np, math
import ll_core as lc
import num_core as nc
import mpmath as mp
mp.mp.dps = 30

print("=== 1. zeta_derivs / Psi2 vs mpmath ===")
labs=[]; ok=True
for rho in [0.08,0.10,0.125,0.16,0.225,0.25]:
    for y in [0.0,0.3,2.0,10.0,60.0,250.0]:
        s = 1.0+rho+1j*y
        z,zp,zpp = nc.zeta_derivs(np.array([s]))
        zm = mp.zeta(mp.mpc(s)); z1=mp.zeta(mp.mpc(s),derivative=1); z2=mp.zeta(mp.mpc(s),derivative=2)
        psi_m = z2/zm-(z1/zm)**2
        err = abs((zpp[0]/z[0]-(zp[0]/z[0])**2) - psi_m)/abs(psi_m)
        labs.append((rho,y,float(err)))
mx = max(e for _,_,e in labs)
print("  max rel err Psi2 vs mpmath:", f"{mx:.2e}")
for rho,y,e in labs:
    if e>1e-8: print(f"   rho={rho} y={y} rel={e:.2e}")

print("\n=== 2. D_batch vs ll_core.D_N (mpmath) ===")
t0=time.time()
ws = [complex(rho,y) for rho in [0.08,0.16,0.2,0.225,0.25] for y in [0.0,0.5,3.0,30.0]]
ref = np.array([lc.D_N(w,194) for w in ws])
ours = nc.D_batch(np.array(ws),194)
rel = np.abs(ours-ref)/np.maximum(np.abs(ref),1e-12)
print("  max rel err:", f"{rel.max():.2e}", " (worst:", ws[int(rel.argmax())], ")")
for w,a,b in list(zip(ws,ours,ref))[:5]:
    print(f"   w={w}: ours={a:.10f} ref={b:.10f} diff={abs(a-b):.2e}")
print("  time:", round(time.time()-t0,2),"s for",len(ws),"pts (ref mpmath incl.)")

print("\n=== 3. D_batch self-consistency: D_N(w) vs ll_core at fine grid, batched timing ===")
wgrid = 0.16 + 1j*np.linspace(-20,20,1001)
t0=time.time(); dd = nc.D_batch(wgrid,194); t1=time.time()
print(f"  1001 pts in {t1-t0:.2f}s -> per 150k: {(t1-t0)/1001*150000:.0f}s")

print("\n=== 4. logPN_batch vs ll_core.log_P_N ===")
ws = [complex(rho,y) for rho in [0.08,0.16,0.225,0.25] for y in [0.0,0.5,3.0,30.0]]
ref = np.array([lc.log_P_N(w,194) for w in ws])
ours = nc.logPN_batch(np.array(ws),194)
rel = np.abs(ours-ref)/np.maximum(np.abs(ref),1e-12)
print("  max rel err:", f"{rel.max():.2e}", "(worst", ws[int(rel.argmax())],")")

print("\n=== 5. logPN accuracy: X=3e5 vs X=3e6 prime list ===")
PR6 = lc.primes_upto(3_000_000); PR6 = PR6[PR6>2].astype(float)
tau=time.time()
for w in [complex(0.08,0.0), complex(0.16,0.5), complex(0.225,3.0), complex(0.25,30.0), complex(0.1,0.2)]:
    a = nc.logPN_batch(np.array([w]),194)[0]
    b = nc.logPN_batch(np.array([w]),194,X=3e6,primes=PR6,LPR=np.log(PR6))[0]
    print(f"  w={w}: X3e5={a:.10f} X3e6={b:.10f} diff={abs(a-b):.2e}")
print("  time", round(time.time()-tau,2))

print("\n=== 6. K_fact vs K_N_beta over grid ===")
N=194; SN=lc.S_ser(N); bad=0
for sa in [0.04,0.06,0.08,0.10,0.125]:
  for sb in [0.04,0.08,0.125]:
    for t,u in [(0.0,0.0),(0.3,0.1),(2.0,2.0),(0.5,9.0),(10.0,10.0),(30.0,0.0),(100.0,100.0),(250.0,249.0)]:
        s=complex(sa,t); z=complex(sb,-u)
        kb = lc.K_N_beta(s,z,SN,N)
        kf = nc.K_fact(s,z,SN,N,lc.P_N(s+z,N))
        if abs(kb)>1e-8:
            rel=abs(kb-kf)/abs(kb)
            if rel>1e-8: bad+=1; print(f"   MISMATCH sa={sa} sb={sb} t={t} u={u}: beta={kb:.6e} fact={kf:.6e} rel={rel:.2e}")
print("  mismatches >1e-8:", bad)
print("\n=== 1b. digamma_c / trigamma_c vs mpmath ===")
errs=[]
for rr in [1.08,2.16,5.0,20.0]:
    for yy in [0.0,0.5,10.0,250.0]:
        z = complex(rr,yy)
        d1 = nc.digamma_c(np.array([z]))[0]; t1 = nc.trigamma_c(np.array([z]))[0]
        d2 = complex(mp.digamma(mp.mpc(z))); t2 = complex(mp.polygamma(1,mp.mpc(z)))
        errs.append(max(abs(d1-d2)/max(abs(d2),1e-30), abs(t1-t2)/max(abs(t2),1e-30)))
print("  max rel err:", f"{max(errs):.2e}")
