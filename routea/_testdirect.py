import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import verify_thm71 as V
ar = V.arithmetic(194,"sin4"); tgt=ar["DminuscS"]
print("target =", tgt, flush=True)
for T in (10.0, 14.0, 20.0):
    t0=time.time()
    rn = V.run(T=T, dt=0.02)             # old (FFT) K for reference at T<=14
    rd = V.run_Kdirect(T=T, dt=0.02)
    print(f"T={T:5.1f} | FFT: D={rn['D']:+.7f} K={rn['K']:+.7f} DK={rn['DK']:+.8f} | direct: K={rd['K']:+.8f} DK={rd['DK']:+.9f} dev={(rd['DK']-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
