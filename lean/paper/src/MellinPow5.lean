import MellinPow4
import MellinContinuous

namespace BandCollapse

open MeasureTheory

theorem inner_integrand_continuousOn {Φ : ℝ → ℂ} {MΦ σ : ℝ} {w : ℂ} {r : ℝ}
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    ContinuousOn (fun p : ℝ × ℝ =>
        (((r - p.2 : ℝ)) : ℂ) ^ (w - 1)
          * ((p.2 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
  have hF1 : ContinuousOn (fun p : ℝ × ℝ => (((r - p.2 : ℝ)) : ℂ) ^ (w - 1))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
    have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log (r - p.2))
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
      refine ContinuousOn.log (continuous_const.sub continuous_snd).continuousOn ?_
      intro q hq
      exact ne_of_gt (by linarith [hq.2.2])
    have hE : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((Real.log (r - p.2) : ℂ) * (w - 1)))
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      exact (Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const
    exact hE.congr (fun q hq => cpow_ofReal_of_pos (by linarith [hq.2.2]) (w - 1))
  have hF2 : ContinuousOn (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I)))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
    have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log p.2)
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
      refine ContinuousOn.log continuous_snd.continuousOn ?_
      intro q hq
      exact ne_of_gt hq.2.1
    have hlin : ContinuousOn (fun p : ℝ × ℝ =>
        (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I))) (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) :=
      (continuous_const.sub (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).continuousOn
    have hE : ContinuousOn (fun p : ℝ × ℝ =>
        Complex.exp ((Real.log p.2 : ℂ) * (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I))))
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      exact (Complex.continuous_ofReal.comp_continuousOn hlog).mul hlin
    exact hE.congr (fun q hq => cpow_ofReal_of_pos hq.2.1 _)
  have hF3 : ContinuousOn (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
    have hg : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_mellin_vertical (Φ := Φ) (c := σ / 2) (M := MΦ) (by positivity) hsupp hcont hMΦ
        (by linarith)
    have h := Continuous.comp_continuousOn
      (s := Set.univ ×ˢ Set.Ioo (0 : ℝ) r)
      (g := fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
      (f := fun p : ℝ × ℝ => p.1) hg continuous_fst.continuousOn
    simpa only [Function.comp_def] using h
  exact (hF1.mul hF2).mul hF3

end BandCollapse
