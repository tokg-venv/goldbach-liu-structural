/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourSingleSlot
import ContourQuadForm
import BandLimitedContour

/-!
# Truncation and the two-line contour

Two things are still missing between `ContourSingleSlot.gchi_single_slot` and the
paper's Theorem 3.1:

1. **Truncation.**  `gchi_single_slot` produces an infinite series
   `-∑_n Λ(n) χ(n) n^{-1/2} H(n)`.  The paper's finite sum over `n ≤ M` is
   justified by the band limit: `H(n) = 0` for `n > e^Ξ`, so only finitely many
   terms survive.  This file proves `HlineOf h σ n = 0` for `e^Ξ < n` from the
   band-limitedness of `t ↦ h(σ+it)` (reusing
   `BandVanishingWeighted.Hweighted_eq_zero_of_integrable`), and then truncates
   the series with `tsum_eq_sum`.

2. **The two-line contour.**  The paper's `Γ_N` is `(α+iℝ) ⊔ (β+iℝ)`, so the
   contour functional is the sum of the `α` and `β` line functionals.  Applying
   the single-slot formula on each line and adding gives a single formula with
   `HcontourOf h α β n = HlineOf h α n + HlineOf h β n`.

As in the single-line case, the `β` branch needs its own instance of the growth
estimate (3.9); both are supplied by one bound on the joint strip
`min α β ≤ Re s ≤ c`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ArithmeticFunction
open scoped Topology

attribute [local instance] Classical.propDecidable

namespace BandCollapse

/-! ## 1. `HlineOf` as a weighted line functional -/

/-- `HlineOf` is `Hweighted` with the test function `t ↦ h(σ+it)`. -/
lemma HlineOf_eq_Hweighted (h : ℂ → ℂ) (σ : ℝ) (n : ℕ) :
    HlineOf h σ n
      = Hweighted σ (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) n := rfl

/-! ## 2. Band-limit truncation -/

/-- **`H(n) = 0` beyond the band.**  If `t ↦ h(σ+it)` is integrable and
band-limited with frequency support in `[-Ξ, Ξ]`, and `σ > -1`, then
`HlineOf h σ n = 0` as soon as `n > e^Ξ`.

This is the step that makes the paper's sum finite. -/
theorem HlineOf_eq_zero_of_band {Ξ σ : ℝ} (hσ : -1 < σ) {h : ℂ → ℂ}
    (hint : Integrable (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)))
    (hb : FourierSupported Ξ (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)))
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HlineOf h σ n = 0 := by
  rw [HlineOf_eq_Hweighted]
  exact Hweighted_eq_zero_of_integrable hσ hint hb hn

/-! ## 3. The two-line functional -/

/-- **`H(n)` on the full contour** `Γ_N = (α+iℝ) ⊔ (β+iℝ)`: the sum of the two
line functionals. -/
noncomputable def HcontourOf (h : ℂ → ℂ) (α β : ℝ) (n : ℕ) : ℂ :=
  HlineOf h α n + HlineOf h β n

/-- **Vanishing on the two-line contour.** -/
theorem HcontourOf_eq_zero {Ξ α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {h : ℂ → ℂ}
    (hintα : Integrable (fun t : ℝ => h ((α : ℂ) + (t : ℂ) * Complex.I)))
    (hintβ : Integrable (fun t : ℝ => h ((β : ℂ) + (t : ℂ) * Complex.I)))
    (hbα : FourierSupported Ξ (fun t : ℝ => h ((α : ℂ) + (t : ℂ) * Complex.I)))
    (hbβ : FourierSupported Ξ (fun t : ℝ => h ((β : ℂ) + (t : ℂ) * Complex.I)))
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HcontourOf h α β n = 0 := by
  unfold HcontourOf
  rw [HlineOf_eq_zero_of_band hα hintα hbα hn, HlineOf_eq_zero_of_band hβ hintβ hbβ hn,
    add_zero]

/-! ## 4. Truncating a series with finite support -/

/-- A series whose terms vanish for `n = 0` and for `n > M` is the finite sum
over `[1, M]`.  No summability is needed: the support is finite. -/
lemma tsum_eq_sum_Icc_of_zero {f : ℕ → ℂ} {M : ℕ}
    (h0 : f 0 = 0) (hM : ∀ n : ℕ, M < n → f n = 0) :
    (∑' n : ℕ, f n) = ∑ n ∈ Finset.Icc 1 M, f n := by
  refine tsum_eq_sum (fun n hn => ?_)
  have hnot : ¬ (1 ≤ n ∧ n ≤ M) := by simpa [Finset.mem_Icc] using hn
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact h0
  · exact hM n (by omega)

set_option maxHeartbeats 1200000 in
/-- **The truncated single-slot formula.**  Same as `gchi_single_slot`, but with
the series truncated at `M`; the hypothesis is exactly what the band limit
provides, `HlineOf h α n = 0` for `n > M`. -/
theorem gchi_single_slot_finite {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N)
    {α c C_I C_h C_h2 : ℝ} (hα : 0 < α) (hαc : α ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hCh : 0 ≤ C_h) (hCh2 : 0 ≤ C_h2)
    (hgchi_hol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {h : ℂ → ℂ} (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hcont : Continuous h)
    (hdecay4 : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4)
    (hdecay2 : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2)
    {M : ℕ} (hzero : ∀ n : ℕ, M < n → HlineOf h α n = 0) :
    (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
        * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
      = -∑ n ∈ Finset.Icc 1 M, (vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ((n : ℂ) ^ (-(1 / 2 : ℂ))) * HlineOf h α n := by
  rw [gchi_single_slot hN χ hα hαc hc hCI hCh hCh2 hgchi_hol hgrowth hhol hcont
    hdecay4 hdecay2]
  congr 1
  have h0 : (vonMangoldt 0 : ℂ) * (χ ((0 : ℕ) : ZMod N)) * (((0 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)))
      * HlineOf h α 0 = 0 := by
    have hz : (vonMangoldt 0 : ℂ) = 0 := by simp
    rw [hz, zero_mul, zero_mul, zero_mul]
  rw [tsum_eq_sum_Icc_of_zero h0 (fun n hn => by rw [hzero n hn, mul_zero])]

set_option maxHeartbeats 1600000 in
/-- **The truncated two-line formula.**  The contour functional over
`Γ_N = (α+iℝ) ⊔ (β+iℝ)` is the single series over `HcontourOf`.

Both lines need the growth estimate (3.9); it is enough to have it on the joint
strip `min α β ≤ Re s ≤ c`. -/
theorem gchi_contour_finite {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N)
    {α β c C_I C_h C_h2 : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hCh : 0 ≤ C_h) (hCh2 : 0 ≤ C_h2)
    (hgchi_hol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {h : ℂ → ℂ} (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hcont : Continuous h)
    (hdecay4 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4)
    (hdecay2 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2)
    {M : ℕ} (hzeroα : ∀ n : ℕ, M < n → HlineOf h α n = 0)
    (hzeroβ : ∀ n : ℕ, M < n → HlineOf h β n = 0) :
    (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
          * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ, gchi N χ ((β : ℂ) + (t : ℂ) * Complex.I)
          * h ((β : ℂ) + (t : ℂ) * Complex.I) / (1 + (β : ℂ) + (t : ℂ) * Complex.I))
      = -∑ n ∈ Finset.Icc 1 M, (vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ((n : ℂ) ^ (-(1 / 2 : ℂ))) * HcontourOf h α β n := by
  have hα' : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
    fun σ hσ t => hgrowth σ ⟨le_trans (min_le_left α β) hσ.1, hσ.2⟩ t
  have hβ' : ∀ σ ∈ Set.Icc β c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
    fun σ hσ t => hgrowth σ ⟨le_trans (min_le_right α β) hσ.1, hσ.2⟩ t
  have h4α : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4 :=
    fun σ hσ t ht => hdecay4 σ ⟨le_trans (min_le_left α β) hσ.1, hσ.2⟩ t ht
  have h4β : ∀ σ ∈ Set.Icc β c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4 :=
    fun σ hσ t ht => hdecay4 σ ⟨le_trans (min_le_right α β) hσ.1, hσ.2⟩ t ht
  have h2α : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2 :=
    fun σ hσ t => hdecay2 σ ⟨le_trans (min_le_left α β) hσ.1, hσ.2⟩ t
  have h2β : ∀ σ ∈ Set.Icc β c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2 :=
    fun σ hσ t => hdecay2 σ ⟨le_trans (min_le_right α β) hσ.1, hσ.2⟩ t
  rw [gchi_single_slot_finite hN χ hα hαc hc hCI hCh hCh2 hgchi_hol hα' hhol hcont
      h4α h2α hzeroα,
    gchi_single_slot_finite hN χ hβ hβc hc hCI hCh hCh2 hgchi_hol hβ' hhol hcont
      h4β h2β hzeroβ]
  simp only [HcontourOf, mul_add, Finset.sum_add_distrib]
  ring

/-! ## 5. The P block over the two-line contour -/

/-- `n^{-1/2}` is `1/√n`, which is what `slotCoeff` uses. -/
lemma cpow_neg_half_eq_inv_sqrt (n : ℕ) :
    (n : ℂ) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt (n : ℝ) : ℝ) : ℂ))⁻¹ := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hcast : (n : ℂ) = Complex.ofReal (n : ℝ) := by simp
  have hexp : (-(1 / 2 : ℂ)) = Complex.ofReal (-(1 / 2 : ℝ)) := by
    rw [Complex.ofReal_neg]
    norm_num
  rw [hcast, hexp, ← Complex.ofReal_cpow hn]
  rw [show (-(1 / 2 : ℝ)) = (-1) / 2 by norm_num, Real.rpow_div_two_eq_sqrt (-1) hn,
    Real.rpow_neg_one]
  exact Complex.ofReal_inv _

set_option maxHeartbeats 2000000 in
/-- **The P block on `Γ_N`.**  If every character's contour functional is the
two-line integral, then the odd-character average of its squared modulus is the
arithmetic quadratic form with `H(n) = HcontourOf h α β n`.

This is the end point of the contour-shift layer: `gchi_contour_finite` evaluates
the two-line integrals, `P_block_eq_quadForm` assembles the average into
`quadForm`, and the band limit `hzeroα`/`hzeroβ` is what makes the sum finite. -/
theorem P_block_contour_eq_quadForm {N M : ℕ} [NeZero N] (hN : 1 ≤ N)
    {α β c C_I C_h C_h2 : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hCh : 0 ≤ C_h) (hCh2 : 0 ≤ C_h2)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {h : ℂ → ℂ} (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hcont : Continuous h)
    (hdecay4 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4)
    (hdecay2 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2)
    {M : ℕ} (hzeroα : ∀ n : ℕ, M < n → HlineOf h α n = 0)
    (hzeroβ : ∀ n : ℕ, M < n → HlineOf h β n = 0)
    (Λχ : DirichletCharacter ℂ N → ℂ)
    (hΛ : ∀ χ : DirichletCharacter ℂ N, Λχ χ
      = (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
            * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ, gchi N χ ((β : ℂ) + (t : ℂ) * Complex.I)
            * h ((β : ℂ) + (t : ℂ) * Complex.I) / (1 + (β : ℂ) + (t : ℂ) * Complex.I))) :
    (2 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then ((‖Λχ χ‖ : ℝ) : ℂ) ^ 2 else 0)
      = quadForm M (fun n => HcontourOf h α β n) (charFactorNat N) := by
  refine P_block_eq_quadForm (fun n => HcontourOf h α β n) Λχ (fun χ => ?_)
  rw [hΛ χ,
    gchi_contour_finite hN χ hα hβ hαc hβc hc hCI hCh hCh2 (hgchi_hol χ) (hgrowth χ)
      hhol hcont hdecay4 hdecay2 hzeroα hzeroβ]
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold slotCoeff
  rw [cpow_neg_half_eq_inv_sqrt]
  ring

end BandCollapse
