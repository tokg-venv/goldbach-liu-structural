import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import verify_thm71 as V
ar = V.arithmetic(194, "sin4"); tgt = ar["DminuscS"]
print("target D-cS = %.12f"%tgt, flush=True)
for (T, dt) in [(20.0,0.02),(30.0,0.02),(40.0,0.02)]:
    t0=time.time(); r=V.run(T=T, dt=dt)
    print(f"a=0.06 T={T:4.1f} dt={dt:.3f} Nt={r['Nt']:5d} | <D>={r['D']:+.9f} <K>={r['K']:+.9f} DK={r['DK']:+.10f} "
          f"dev={(r['DK']-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
print("done", flush=True)
