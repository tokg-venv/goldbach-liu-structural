/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix
import Mathlib.Analysis.MellinInversion

/-! # Mellin convergence and holomorphy of the single-scale profile -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Asymptotics
open scoped Topology

namespace BandCollapse

/-- The Mellin transform of the single-scale profile on the positive half-line. -/
def FhMellin (Ξ α β : ℝ) (f : ℝ → ℂ) : ℂ → ℂ :=
  mellin (fun x => (Fh Ξ α β f x : ℂ))

private theorem Fh_mellin_bounds {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (a : ℝ) :
    let g := fun x => (Fh Ξ α β f x : ℂ)
    LocallyIntegrableOn g (Set.Ioi 0) ∧ (g =O[atTop] (fun x => x^(-a))) ∧
      (g =O[𝓝[>] 0] (fun x => x^(-(0:ℝ)))) := by
  let g := fun x => (Fh Ξ α β f x : ℂ)
  have hc : ContinuousOn g (Set.Ici 0) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_Fh hΞ hf)
  refine ⟨(hc.mono Set.Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi, ?_, ?_⟩
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (2 * Real.exp Ξ)] with x hx
    simp only [Fh_eq_zero_of_exp_le hΞ hx, Complex.ofReal_zero, norm_zero, one_mul]
    exact norm_nonneg _
  · have ht := (hc 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    simpa only [neg_zero, Real.rpow_zero] using ht.isBigO_one ℝ

/-- Absolute convergence on the entire open right half-plane. -/
theorem mellinConvergent_Fh {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (fun x => (Fh Ξ α β f x : ℂ)) w := by
  obtain ⟨hl, ht, hb⟩ := Fh_mellin_bounds (α := α) (β := β) hΞ hf (w.re+1)
  exact mellinConvergent_of_isBigO_rpow hl ht (lt_add_one _) hb hw

/-- Holomorphy of the single-scale Mellin transform on Re w > 0. -/
theorem differentiableAt_FhMellin {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (FhMellin Ξ α β f) w := by
  obtain ⟨hl, ht, hb⟩ := Fh_mellin_bounds (α := α) (β := β) hΞ hf (w.re+1)
  exact mellin_differentiableAt_of_isBigO_rpow hl ht (lt_add_one _) hb hw

/-- At the potential pole of the density the single-scale transform vanishes. -/
theorem FhMellin_one {Ξ α β : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    FhMellin Ξ α β f 1 = 0 := by
  simp only [FhMellin, mellin, sub_self, Complex.cpow_zero, one_smul,
    integral_complex_ofReal, integral_Fh_eq_zero hΞ hf, Complex.ofReal_zero]

end BandCollapse
