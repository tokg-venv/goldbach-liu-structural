import ContourTruncation
import ContourDMirror
import BandTest

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The band-limited contour class and the `P`-block quadratic form

This file supplies the interface that was missing between the contour evaluation of
the `P` block (`ContourTruncation.P_block_contour_eq_quadForm`) and the abstract
hypothesis `Operator.PNQuadFormIdentity`:

* `BandContour` bundles the data of a band-limited test function: the frequency
  profile `Psi` (smooth, compactly supported, supported in the band `bandRadius Xi`),
  the two vertical restrictions, Schwartz-type decay on the strip, and the
  boundedness of the conjugate line functional `KcontourAt`;
* `Pslot` is the two-line `g_chi` contour functional `Lambda_chi` of a contour element;
* `PquadForm` is the `P`-block quadratic form `(2/phi) sum_{chi odd} |Lambda_chi|^2`;
* `PquadForm_eq_quadForm` proves that on the band-limited class it equals the
  arithmetic quadratic form `quadForm M (HcontourAt h) (charFactorNat N)`.

This is the `P`-block analogue of `ContourDMirror.hD_holds` for the `D` block.
-/

noncomputable section

open MeasureTheory ArithmeticFunction
open scoped Topology BigOperators

namespace BandCollapse

attribute [local instance] Classical.propDecidable

/-- **A band-limited contour element.**  The data is a smooth compactly supported
frequency profile `Psi`; the two contour lines are the restrictions of `holBand Psi`
to `Re s = alpha` and `Re s = beta`.  The decay fields are the Schwartz decay of those
restrictions on the joint strip, and `Kbound` is the boundedness of the conjugate line
functional used by the `D` block. -/
structure BandContour (M : ℕ) (α β c C_h2 C_h4 K Ξ : ℝ) (Ψ : ℝ → ℂ)
    (h : ContourFun) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ
  compact : HasCompactSupport Ψ
  nonnegXi : 0 ≤ Ξ
  support : ∀ ξ : ℝ, bandRadius Ξ < |ξ| → Ψ ξ = 0
  expM : Real.exp Ξ ≤ (M : ℝ)
  decay2 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
    ‖holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2
  decay4 : ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ, 1 ≤ |t| →
    ‖holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h4 / (1 + |t|) ^ 4
  lineα : h.1 = fun t : ℝ => holBand Ψ ((α : ℂ) + (t : ℂ) * Complex.I)
  lineβ : h.2 = fun t : ℝ => holBand Ψ ((β : ℂ) + (t : ℂ) * Complex.I)
  Kbound : ∀ n : ℕ, ‖KcontourAt h α β n‖ ≤ K
  Hreal : ∀ n : ℕ, HcontourAt h α β n = KcontourAt h α β n
  /-- The contour data is real-valued on the two lines (the paper's real window case). -/
  lineReal : ∀ t : ℝ, (starRingEnd ℂ (h.1 t) = h.1 t) ∧ (starRingEnd ℂ (h.2 t) = h.2 t)

variable {M : ℕ} {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}

/-- `holBand Ψ` is continuous (it is entire). -/
theorem bandContour_continuous_holBand (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    Continuous (holBand Ψ) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (holBand_differentiableAt B.compact B.smooth s).continuousAt

/-- The first line is continuous. -/
theorem bandContour_continuous_line1 (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    Continuous h.1 := by
  rw [B.lineα]
  exact (bandContour_continuous_holBand B).comp (by fun_prop)

/-- The second line is continuous. -/
theorem bandContour_continuous_line2 (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    Continuous h.2 := by
  rw [B.lineβ]
  exact (bandContour_continuous_holBand B).comp (by fun_prop)

/-- The first line decays like `(1+|t|)^{-2}`. -/
theorem bandContour_decay_line1 (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) (hαc : α ≤ c) :
    ∀ t : ℝ, ‖h.1 t‖ ≤ C_h2 / (1 + |t|) ^ 2 := by
  intro t
  rw [B.lineα]
  exact B.decay2 α ⟨min_le_left α β, hαc⟩ t

/-- The second line decays like `(1+|t|)^{-2}`. -/
theorem bandContour_decay_line2 (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) (hβc : β ≤ c) :
    ∀ t : ℝ, ‖h.2 t‖ ≤ C_h2 / (1 + |t|) ^ 2 := by
  intro t
  rw [B.lineβ]
  exact B.decay2 β ⟨min_le_right α β, hβc⟩ t

/-- `K(n)` vanishes beyond the band on the two-line contour. -/
theorem bandContour_Kband (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hα1 : -1 < α) (hβ1 : -1 < β) {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    KcontourAt h α β n = 0 := by
  unfold KcontourAt
  rw [B.lineα, B.lineβ]
  rw [KAt_eq_zero_of_band hα1 (holBand_integrable_line B.compact B.smooth α)
      (holBand_fourierSupported_line B.compact B.smooth B.nonnegXi B.support α) hn,
    KAt_eq_zero_of_band hβ1 (holBand_integrable_line B.compact B.smooth β)
      (holBand_fourierSupported_line B.compact B.smooth B.nonnegXi B.support β) hn,
    add_zero]

/-- The `H` line functional on the first line vanishes beyond the band. -/
theorem bandContour_Hzero_alpha (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hα1 : -1 < α) {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HlineOf (holBand Ψ) α n = 0 :=
  holBand_HlineOf_eq_zero B.compact B.smooth B.nonnegXi B.support hα1 hn

/-- The `H` line functional on the second line vanishes beyond the band. -/
theorem bandContour_Hzero_beta (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hβ1 : -1 < β) {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HlineOf (holBand Ψ) β n = 0 :=
  holBand_HlineOf_eq_zero B.compact B.smooth B.nonnegXi B.support hβ1 hn


/-! ## The `P`-block quadratic form -/

/-- **The two-line `g_chi` contour functional** `Lambda_chi`: the sum of the integrals
over the lines `alpha + iR` and `beta + iR`.  This is the `Lambda_chi` of
`ContourTruncation.P_block_contour_eq_quadForm`. -/
noncomputable def Pslot (N : ℕ) [NeZero N] (α β : ℝ) (h : ContourFun)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I) * h.1 t
      / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
  + (∫ t : ℝ, gchi N χ ((β : ℂ) + (t : ℂ) * Complex.I) * h.2 t
      / (1 + (β : ℂ) + (t : ℂ) * Complex.I))

/-- **The `P`-block quadratic form** on the contour: the odd-character average of the
squared modulus of `Lambda_chi`. -/
noncomputable def PquadForm (N : ℕ) [NeZero N] (α β : ℝ) (h : ContourFun) : ℂ :=
  (2 / (N.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ.Odd then ((‖Pslot N α β h χ‖ : ℝ) : ℂ) ^ 2 else 0

set_option maxHeartbeats 2400000 in
/-- **The `P`-block evaluation on the band-limited class.**  On a contour element in
`BandContour`, the `P`-block quadratic form equals the arithmetic quadratic form with
`H = HcontourAt h alpha beta`.  This is the `P`-block analogue of `hD_holds`. -/
theorem PquadForm_eq_quadForm {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))) :
    PquadForm N α β h = quadForm M (fun n => HcontourAt h α β n) (charFactorNat N) := by
  have hα1 : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  have hexp_lt : ∀ {n : ℕ}, M < n → Real.exp Ξ < (n : ℝ) := by
    intro n hn
    exact lt_of_le_of_lt B.expM (by exact_mod_cast hn)
  have hzeroα : ∀ n : ℕ, M < n → HlineOf (holBand Ψ) α n = 0 :=
    fun n hn => bandContour_Hzero_alpha B hα1 (hexp_lt hn)
  have hzeroβ : ∀ n : ℕ, M < n → HlineOf (holBand Ψ) β n = 0 :=
    fun n hn => bandContour_Hzero_beta B hβ1 (hexp_lt hn)
  have hΛ : ∀ χ : DirichletCharacter ℂ N,
      Pslot N α β h χ
        = (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
              * holBand Ψ ((α : ℂ) + (t : ℂ) * Complex.I)
              / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
          + (∫ t : ℝ, gchi N χ ((β : ℂ) + (t : ℂ) * Complex.I)
              * holBand Ψ ((β : ℂ) + (t : ℂ) * Complex.I)
              / (1 + (β : ℂ) + (t : ℂ) * Complex.I)) := by
    intro χ
    unfold Pslot
    rw [B.lineα, B.lineβ]
  have key := P_block_contour_eq_quadForm (M := M) hN hα hβ hαc hβc hc hCI hC4 hC2
    hgchi_hol hgrowth (holBand_differentiableOn B.compact B.smooth)
    (bandContour_continuous_holBand B) B.decay4 B.decay2 hzeroα hzeroβ
    (fun χ => Pslot N α β h χ) hΛ
  have hconv : (fun n => HcontourAt h α β n)
      = fun n => HcontourOf (holBand Ψ) α β n := by
    funext n
    unfold HcontourAt HcontourOf
    rw [B.lineα, B.lineβ]
    simp only [HlineAt_eq_HlineOf]
  rw [hconv]
  simpa [PquadForm] using key

end BandCollapse