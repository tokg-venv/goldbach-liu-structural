import BandVanishingWeighted
import Mathlib

/-!
# The two-line contour `Γ_N`, and band-limited test functions

The paper's contour is `Γ_N = (α_N + iℝ) ⊔ (β + iℝ)`: **two** vertical lines, both
carrying positive arc length, with no `1/(2π)` factor.  `Contour.lean` models the
associated Hilbert space as `L²(ℝ) × L²(ℝ)` and `Hcontour` as the sum of the two
line functionals.  This module gives the corresponding statements for the
concrete integral form `Hweighted`:

* `HcontourWeighted α β gα gβ n = Hweighted α gα n + Hweighted β gβ n`;
* it vanishes as soon as both lines are band-limited with the same radius `Ξ`
  and `n > e^Ξ`.

The second purpose of this module is to **derive** the two hypotheses that
`BandVanishingWeighted.Hweighted_eq_zero_of_integrable` takes as input,
`Integrable g` and `FourierSupported Ξ g`, from a concrete class of test
functions: inverse Fourier transforms of Schwartz densities supported in a band.

## The `2π` in the band radius

`lineFourier` uses the `e^{-iξt}` convention, while Mathlib's `𝓕` uses
`e^{-2πiξt}`.  The two are related by

  `lineFourier f ξ = 𝓕 f (ξ / (2π))`   (`lineFourier_eq_fourier`),

so a density supported in `[-Ξ/(2π), Ξ/(2π)]` in Mathlib's convention produces a
function whose `lineFourier` is supported in `[-Ξ, Ξ]`.  The factor is isolated in
`bandRadius Ξ = Ξ / (2π)` so that the final statements keep the paper's threshold
`n > e^Ξ`.

Nothing here uses GRH or Lemma 3.4.
-/

open MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace BandCollapse

/-! ## Bridge to Mathlib's Fourier transform -/

/-- `lineFourier` is Mathlib's Fourier transform at frequency `ξ/(2π)`. -/
theorem lineFourier_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    lineFourier f ξ = 𝓕 f (ξ / (2 * Real.pi)) := by
  rw [Real.fourier_eq']
  unfold lineFourier
  have key : ∀ t : ℝ,
      Complex.exp ((↑(-2 * Real.pi * (t * (ξ / (2 * Real.pi)))) : ℂ) * Complex.I)
        = Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) := by
    intro t
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [Real.inner_apply, smul_eq_mul, key t, mul_comm]

/-- **Fourier inversion for `lineFourier`:** on the inverse Fourier transform of a
Schwartz density, `lineFourier` reproduces the density. -/
theorem lineFourier_fourierInv (Ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    lineFourier ((((𝓕⁻ Ψ : 𝓢(ℝ, ℂ))) : ℝ → ℂ)) ξ = Ψ (ξ / (2 * Real.pi)) := by
  rw [lineFourier_eq_fourier]
  change 𝓕 (𝓕⁻ Ψ : 𝓢(ℝ, ℂ)) (ξ / (2 * Real.pi)) = Ψ (ξ / (2 * Real.pi))
  simp

/-! ## Deriving `Integrable` and `FourierSupported` from a band-limited density -/

/-- The band radius in Mathlib's `e^{-2πist}` convention that corresponds to a
band radius `Ξ` in the `e^{-ist}` convention of `lineFourier`. -/
noncomputable def bandRadius (Ξ : ℝ) : ℝ := Ξ / (2 * Real.pi)

/-- **`L¹` comes for free:** an inverse Fourier transform of a Schwartz function
is Schwartz, hence integrable. -/
theorem integrable_fourierInv (Ψ : 𝓢(ℝ, ℂ)) :
    Integrable ((((𝓕⁻ Ψ : 𝓢(ℝ, ℂ))) : ℝ → ℂ) : ℝ → ℂ) :=
  (𝓕⁻ Ψ).integrable

/-- **Band-limitedness comes for free:** if the density is supported in the band
`[-Ξ/(2π), Ξ/(2π)]`, the inverse Fourier transform has `lineFourier` supported in
`[-Ξ, Ξ]`. -/
theorem fourierSupported_fourierInv {Ξ : ℝ} {Ψ : 𝓢(ℝ, ℂ)}
    (hΨ : tsupport Ψ ⊆ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)) :
    FourierSupported Ξ ((((𝓕⁻ Ψ : 𝓢(ℝ, ℂ))) : ℝ → ℂ)) := by
  intro ξ hξ
  rw [lineFourier_fourierInv]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx : ξ / (2 * Real.pi) ∉ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ) := by
    have hlt : bandRadius Ξ < |ξ / (2 * Real.pi)| := by
      unfold bandRadius
      rw [abs_div, abs_of_pos h2π]
      exact div_lt_div_of_pos_right hξ h2π
    intro hcon
    have hle : |ξ / (2 * Real.pi)| ≤ bandRadius Ξ := by
      rw [abs_le]
      exact ⟨hcon.1, hcon.2⟩
    linarith
  have hnot : ξ / (2 * Real.pi) ∉ tsupport Ψ := fun hmem => hx (hΨ hmem)
  by_contra hne
  exact hnot (subset_tsupport Ψ (Function.mem_support.mpr hne))

/-! ## The paper's two-line contour -/

/-- **`H(n)` on the full contour** `Γ_N = (α+iℝ) ⊔ (β+iℝ)`: the sum of the two
line functionals, each with its own `n^{-σ}` weight and its own `1/(1+s)`. -/
noncomputable def HcontourWeighted (α β : ℝ) (gα gβ : ℝ → ℂ) (n : ℕ) : ℂ :=
  Hweighted α gα n + Hweighted β gβ n

/-- **Vanishing on `Γ_N`.**  If both lines are band-limited with the same radius
`Ξ` and `n > e^Ξ`, the contour functional vanishes. -/
theorem HcontourWeighted_eq_zero {Ξ α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {gα gβ : ℝ → ℂ} (hintα : Integrable gα) (hintβ : Integrable gβ)
    (hbα : FourierSupported Ξ gα) (hbβ : FourierSupported Ξ gβ)
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HcontourWeighted α β gα gβ n = 0 := by
  unfold HcontourWeighted
  rw [Hweighted_eq_zero_of_integrable hα hintα hbα hn,
    Hweighted_eq_zero_of_integrable hβ hintβ hbβ hn, add_zero]

/-- **End-to-end form.**  Take two Schwartz densities supported in the band
`[-Ξ/(2π), Ξ/(2π)]`; their inverse Fourier transforms are integrable and
`Ξ`-band-limited, so `H(n)` on `Γ_N` vanishes for `n > e^Ξ`.

This is the paper's `H(n) = 0` for `n > e^Ξ` with both hypotheses on the test
function *derived* rather than assumed. -/
theorem HcontourWeighted_eq_zero_of_schwartz {Ξ α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {Ψα Ψβ : 𝓢(ℝ, ℂ)}
    (hΨα : tsupport Ψα ⊆ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
    (hΨβ : tsupport Ψβ ⊆ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HcontourWeighted α β ((((𝓕⁻ Ψα : 𝓢(ℝ, ℂ))) : ℝ → ℂ)) ((((𝓕⁻ Ψβ : 𝓢(ℝ, ℂ))) : ℝ → ℂ)) n = 0 :=
  HcontourWeighted_eq_zero hα hβ (integrable_fourierInv Ψα) (integrable_fourierInv Ψβ)
    (fourierSupported_fourierInv hΨα) (fourierSupported_fourierInv hΨβ) hn

end BandCollapse
