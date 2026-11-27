import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import verify_thm71 as V
ar = V.arithmetic(194, "sin4"); tgt = ar["DminuscS"]
print("target = %.12f"%tgt, flush=True)
for T in (20.0, 25.0, 30.0, 40.0):
    t0=time.time(); r=V.run_Kdirect(T=T, dt=0.02)
    print(f"T={T:5.1f} Nt={r['Nt']:5d} | <D>={r['D']:+.9f} <K>={r['K']:+.9f} DK={r['DK']:+.10f} dev={(r['DK']-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
print("done", flush=True)
