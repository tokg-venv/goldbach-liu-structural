import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import verify_thm71 as V
ar = V.arithmetic(194,"sin4"); tgt=ar["DminuscS"]
print("target=%.12f"%tgt, flush=True)
t0=time.time(); r=V.run_Kdirect(T=50.0, dt=0.02)
print(f"T=50.0 a=0.06 | <D>={r['D']:+.9f} <K>={r['K']:+.9f} DK={r['DK']:+.10f} dev={(r['DK']-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
for a in (0.04, 0.08):
    t0=time.time(); r=V.run_Kdirect(alpha=a, T=40.0, dt=0.02)
    print(f"T=40.0 a={a:.2f} | <D>={r['D']:+.9f} <K>={r['K']:+.9f} DK={r['DK']:+.10f} dev={(r['DK']-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
print("done", flush=True)
