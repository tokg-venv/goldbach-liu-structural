
import ll_core as L
for T,dt in [(3.0,0.05),(10.0,0.03),(20.0,0.03)]:
    r = L.normP(97, 0.06, 0.125, T=T, dt=dt)
    print(f"T={T} dt={dt}: ||P||={r['normP']:.4f} trP={r['trP']:.3f} effrank={r['effrank']:.1f}", flush=True)
