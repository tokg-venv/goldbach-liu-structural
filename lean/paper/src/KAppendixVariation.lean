/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix

/-! # Finite variation of the Appendix K scale profile -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace BandCollapse

/-- The weighted line profile has uniformly bounded total variation on finite
increasing samples, including samples passing through the square-root endpoint. -/
theorem weightedLplus_variation_bound {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (x : ℕ → ℝ), Monotone x → ∀ n,
      (∑ k ∈ Finset.range n, ‖weightedLplus Ξ α β hhat (x (k+1)) -
        weightedLplus Ξ α β hhat (x k)‖) ≤ V := by
  let g := weightedLplus Ξ α β hhat
  let a := Real.exp (-Ξ)
  let b := Real.exp Ξ
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  let C := (Real.sqrt (2 * Real.pi) : ℂ) * ∑ σ ∈ ({α, β} : Finset ℝ),
    ∫ ξ in (-Ξ)..(max (-Ξ) (-Real.log a)), hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)
  have hlo {x : ℝ} (hx : x ≤ a) : g x = C * (Real.sqrt x : ℂ) := by
    unfold g weightedLplus C
    rw [max_eq_right hx]
    ring
  have hhi {x : ℝ} (hx : b ≤ x) : g x = 0 := weightedLplus_eq_zero_of_exp_le hΞ hx
  obtain ⟨L, hL⟩ := ((contDiffOn_weightedLplus (α := α) (β := β) hΞ h).mono
    (show Set.Icc a b ⊆ Set.Ioi 0 from fun x hx => ha.trans_le hx.1)).exists_lipschitzOnWith
    (by simp) (convex_Icc ..) isCompact_Icc
  let l := fun x : ℝ => Real.sqrt (min x a)
  let r := fun x : ℝ => min (max a x) b
  have hl : Monotone l := fun x y hxy => Real.sqrt_le_sqrt (min_le_min_right _ hxy)
  have hr : Monotone r := fun x y hxy => min_le_min_right _ (max_le_max_left _ hxy)
  have hrmem (x : ℝ) : r x ∈ Set.Icc a b := ⟨le_min (le_max_left _ _) hab, min_le_right _ _⟩
  have hsplit (x : ℝ) : g x = C * ((l x : ℂ) - (Real.sqrt a : ℂ)) + g (r x) := by
    by_cases hx : x ≤ a
    · simp only [l, r, max_eq_left hx, min_eq_left hx, min_eq_left hab, hlo hx, hlo le_rfl]
      ring
    · have hax := le_of_not_ge hx
      simp only [l, r, min_eq_right hax, max_eq_right hax, sub_self, mul_zero, zero_add]
      by_cases hxb : x ≤ b
      · rw [min_eq_left hxb]
      · rw [min_eq_right (le_of_not_ge hxb), hhi (le_of_not_ge hxb), hhi le_rfl]
  let H := fun x => ‖C‖ * l x + (L : ℝ) * r x
  have hj {x y : ℝ} (hxy : x ≤ y) : ‖g y - g x‖ ≤ H y - H x := by
    have hLip : ‖g (r y) - g (r x)‖ ≤ (L : ℝ) * (r y - r x) := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr hxy))]
        using hL.dist_le_mul _ (hrmem y) _ (hrmem x)
    calc
      _ = ‖C * ((l y - l x : ℝ) : ℂ) + (g (r y) - g (r x))‖ := by
        congr 1
        conv_lhs => rw [hsplit y, hsplit x]
        push_cast
        ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _) hLip)
      _ = H y - H x := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hl hxy))]
        unfold H
        ring
  refine ⟨‖C‖ * Real.sqrt a + L * b, by positivity, fun x hx n => ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range n, (H (x (k+1)) - H (x k)) :=
      Finset.sum_le_sum fun k _ => hj (hx (Nat.le_succ k))
    _ = H (x n) - H (x 0) := Finset.sum_range_sub (fun k => H (x k)) n
    _ ≤ _ := by
      have h0 : 0 ≤ H (x 0) := add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg L.coe_nonneg (ha.le.trans (hrmem _).1))
      exact (sub_le_self _ h0).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hrmem _).2 L.coe_nonneg))

private theorem integral_product_variation {g : ℝ → ℂ} {V : ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g)
    (hV : ∀ (x : ℕ → ℝ), Monotone x → ∀ n,
      (∑ k ∈ Finset.range n, ‖g (x (k+1)) - g (x k)‖) ≤ V)
    (u : ℕ → ℝ → ℝ) (hu : ∀ k, Continuous (u k)) (hm : ∀ t, Monotone (fun k => u k t))
    (n : ℕ) :
    let J (k : ℕ) := ∫ t : ℝ, starRingEnd ℂ (g t) * g (u k t)
    (∑ k ∈ Finset.range n, ‖J (k+1) - J k‖) ≤ (∫ t : ℝ, ‖g t‖) * V := by
  let f (k : ℕ) (t : ℝ) := starRingEnd ℂ (g t) * g (u k t)
  have hc' : HasCompactSupport (fun t => starRingEnd ℂ (g t)) := by
    have ht : Function.support (fun t => starRingEnd ℂ (g t)) = Function.support g := by
      ext x; simp [Function.mem_support]
    simpa only [HasCompactSupport, tsupport, ht] using hc
  have hi (k : ℕ) : Integrable (f k) :=
    (((Complex.continuous_conj.comp hg).mul (hg.comp (hu k))).integrable_of_hasCompactSupport
      (hc'.mul_right))
  let d (k : ℕ) (t : ℝ) := ‖f (k+1) t - f k t‖
  have hd (k : ℕ) : Integrable (d k) := ((hi (k+1)).sub (hi k)).norm
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∫ t : ℝ, d k t := by
      apply Finset.sum_le_sum
      intro k _
      change ‖(∫ t, f (k+1) t) - ∫ t, f k t‖ ≤ _
      rw [← integral_sub (hi (k+1)) (hi k)]
      exact norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ∑ k ∈ Finset.range n, d k t :=
      (integral_finsetSum _ (fun k _ => hd k)).symm
    _ ≤ ∫ t : ℝ, ‖g t‖ * V := by
      apply integral_mono (integrable_finsetSum _ fun k _ => hd k)
        ((hg.integrable_of_hasCompactSupport hc).norm.mul_const V)
      intro t
      have hterm (k) : d k t = ‖g t‖ * ‖g (u (k+1) t) - g (u k t)‖ := by
        simp only [d, f, ← mul_sub, norm_mul, Complex.norm_conj]
      simp only [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hV _ (hm t) n) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- Total variation of F_h on the nonnegative scales, uniformly on finite partitions. -/
theorem Fh_variation_bound {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (x : ℕ → ℝ), (∀ k, 0 ≤ x k) → Monotone x → ∀ n,
      (∑ k ∈ Finset.range n, |Fh Ξ α β hhat (x (k+1)) - Fh Ξ α β hhat (x k)|) ≤ V := by
  obtain ⟨V, hV₀, hV⟩ := weightedLplus_variation_bound (α := α) (β := β) hΞ h
  let g := weightedLplus Ξ α β hhat
  have hgc : Continuous g := continuous_weightedLplus h
  have hgs : HasCompactSupport g := weightedLplus_hasCompactSupport hΞ
  let A := (∫ t : ℝ, ‖g t‖) * V
  have hA : 0 ≤ A := mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hV₀
  refine ⟨2*A+A, by positivity, fun x hx hm n => ?_⟩
  let f := I1 Ξ α β hhat
  let j := I3 Ξ α β hhat
  have hf : (∑ k ∈ Finset.range n, ‖f (x (k+1)) - f (x k)‖) ≤ A := by
    simp only [f, I1_eq_integral_weightedLplus (hx _)]
    exact integral_product_variation hgc hgs hV (fun k t => t + x k)
      (fun _ => continuous_id.add continuous_const) (fun _ _ _ hab => add_le_add_right (hm hab) _) n
  have hj : (∑ k ∈ Finset.range n, ‖j (x (k+1)) - j (x k)‖) ≤ A := by
    simp only [j, I3_eq_integral_weightedLplus]
    exact integral_product_variation hgc hgs hV (fun k t => x k - t)
      (fun _ => continuous_const.sub continuous_id) (fun _ _ _ hab => sub_le_sub_right (hm hab) _) n
  calc
    _ ≤ ∑ k ∈ Finset.range n, (2 * ‖f (x (k+1)) - f (x k)‖ + ‖j (x (k+1)) - j (x k)‖) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have heq : Fh Ξ α β hhat (x (k+1)) - Fh Ξ α β hhat (x k) =
          2 * (f (x (k+1)) - f (x k)).re - (j (x (k+1)) - j (x k)).re := by
        simp only [f, j, Fh, Complex.sub_re]; ring
      rw [heq]
      have habs := abs_sub_le (2 * (f (x (k+1)) - f (x k)).re) 0 (j (x (k+1)) - j (x k)).re
      simp only [sub_zero, zero_sub, abs_neg] at habs
      refine habs.trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Complex.abs_re_le_norm (f (x (k+1)) - f (x k)),
        Complex.abs_re_le_norm (j (x (k+1)) - j (x k))]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

end BandCollapse
