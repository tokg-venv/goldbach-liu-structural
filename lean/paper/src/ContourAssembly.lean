import ContourPBlock

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Class-restricted assembly of the contour-shift identities

`Operator.PN_collapse` and `Operator.T_quadForm_vanishes` state the contour-shift
hypotheses `hshift`, `hD`, `hK`, `hadd` uniformly over all `ContourFun`; the actual
proofs only work on the class of band-limited contour elements.  This file packages the
class-restricted statements:

* `PNQuadFormIdentity_on_band`: the P-block identity for `PquadForm` on `BandContour`;
* `PN_collapse_on_band`: the diagonal form of the P-block quadratic form (Theorem 3.1);
* `hD_on_band`: the D-block identity (the `hD` hypothesis), as a theorem;
* `T_quad_zero_on_band`: the class-restricted Corollary 3.3, with the `K`-vanishing and
  the additivity of the quadratic form in the kernel as explicit class-restricted
  hypotheses (to be discharged by the `K`-block and `hadd` work).

This fixes the quantifier mismatch of the `Operator` versions: `hshift`/`hD` are
falsifiable for arbitrary contour functions, so they must be stated on the class.
-/

noncomputable section

open scoped BigOperators
open ArithmeticFunction

namespace BandCollapse

/-- **The P-block identity on the band-limited class.**  This is the class-restricted
form of `Operator.PNQuadFormIdentity`: `quadP = PquadForm N alpha beta` and
`H = fun h n => HcontourAt h alpha beta n`. -/
theorem PNQuadFormIdentity_on_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      PquadForm N α β h = quadForm M (fun n => HcontourAt h α β n) (charFactorNat N) := by
  intro h B
  exact PquadForm_eq_quadForm B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth

/-- **Theorem 3.1 on the band-limited class**: the P-block quadratic form is the
diagonal sum over the integers coprime to `N`. -/
theorem PN_collapse_on_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hN0 : 0 < N) (hM : 2 * M < N) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      PquadForm N α β h
        = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
            (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * HcontourAt h α β m
              * (starRingEnd ℂ) (HcontourAt h α β m) := by
  intro h B
  rw [PNQuadFormIdentity_on_band hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth h B]
  exact quadForm_diagonal hN0 hM (fun n => HcontourAt h α β n)

/-- **The `hD` hypothesis, class-restricted and proved.**  This is the band-limited
version of `ContourDMirror.hD_of_band`: on `BandContour` the D-block quadratic form is
the diagonal sum in `KcontourAt`. -/
theorem hD_on_band {N M : ℕ} [NeZero N]
    {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hC2 : 0 ≤ C_h2) (hK : 0 ≤ K) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      -DquadForm N α β h
        = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
            (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * KcontourAt h α β m
              * (starRingEnd ℂ) (KcontourAt h α β m) := by
  intro h B
  have hα1 : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  refine hD_of_band hα hβ hα1 hβ1 hC2 hK
    (bandContour_continuous_line1 B) (bandContour_continuous_line2 B)
    (bandContour_decay_line1 B hαc) (bandContour_decay_line2 B hβc) B.Kbound ?_
  intro n hn
  exact bandContour_Kband B hα1 hβ1 (lt_of_le_of_lt B.expM (by exact_mod_cast hn))

/-- **Class-restricted Corollary 3.3.**  On the band-limited class, if the `K` block
vanishes and the total quadratic form is the alternating sum of the three blocks, then
the total quadratic form vanishes.  The two hypotheses are the class-restricted forms of
`Operator.KNVanishes` and `Operator.T_quadForm_vanishes`'s `hadd`. -/
theorem T_quad_zero_on_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hN0 : 0 < N) (hM : 2 * M < N)
    (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK0 : 0 ≤ K)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (quadK quadT : ContourFun → ℂ)
    (hK : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h → quadK h = 0)
    (hadd : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      quadT h = PquadForm N α β h - (-DquadForm N α β h) - quadK h) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h → quadT h = 0 := by
  intro h B
  have hP := PN_collapse_on_band (N := N) (M := M) hN hα hβ hαc hβc hc hCI hC2 hC4
    hgchi_hol hgrowth hN0 hM h B
  have hD := hD_on_band (N := N) (M := M) hα hβ hαc hβc hC2 hK0 h B
  rw [hadd h B, hP, hD, hK h B]
  have hs : (∑ x ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
      (vonMangoldt x : ℂ) ^ 2 / (x : ℂ) * HcontourAt h α β x
        * (starRingEnd ℂ) (HcontourAt h α β x))
      = ∑ x ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
      (vonMangoldt x : ℂ) ^ 2 / (x : ℂ) * KcontourAt h α β x
        * (starRingEnd ℂ) (KcontourAt h α β x) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [B.Hreal x]
  rw [hs]
  ring

end BandCollapse