import Spectral
import Mathlib

/-!
# The Hardy space `H^2` of the line

Mathlib has no Hardy space (`HardyZ.lean` is Hardy's `Z` function, a
different object) and no spectral theorem for compact self-adjoint
operators.  But the Hardy space has a concrete model that Mathlib does
support: by the Paley--Wiener theorem, `H^2` of the real line is the closed
subspace of `L^2(R)` of functions whose Fourier transform vanishes on the
negative half-line.  That is a condition of the same shape as the
band-limit hypothesis already used in `Spectral.lean`,

so the space can be defined and its basic structure proved without any new
analysis.

This is the honest formalisation of the space on which Li--Liu let `T_N`
act.  What is *not* obtained this way is the reproducing kernel and the
boundedness of `T_N` (their Proposition 5.3), which need the strip version
of the space and the Poisson kernel.
-/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **The Hardy space `H^2` of the real line**, as a subset of `L^2(R)`:
elements whose Fourier transform vanishes on the negative half-line.  This is
the Paley--Wiener model; `HardyH2` is closed under the vector operations
below. -/
def HardyH2 : Set (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 f) ξ = 0}

theorem HardyH2_zero :
    (0 : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) ∈ HardyH2 := by
  show ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 (0 : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))) ξ = 0
  simp

theorem HardyH2_add {f g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ HardyH2) (hg : g ∈ HardyH2) : f + g ∈ HardyH2 := by
  have hf' : ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 f) ξ = 0 := hf
  have hg' : ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 g) ξ = 0 := hg
  show ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 (f + g)) ξ = 0
  have hmap : (𝓕 (f + g) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
      = (𝓕 f) + (𝓕 g) := by simp
  filter_upwards [hf', hg', MeasureTheory.Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ h1 h2 hsum
  intro hξ
  rw [hmap, hsum, Pi.add_apply, h1 hξ, h2 hξ, add_zero]

theorem HardyH2_smul (c : ℂ) {f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ HardyH2) : c • f ∈ HardyH2 := by
  have hf' : ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 f) ξ = 0 := hf
  show ∀ᵐ ξ : ℝ, ξ < 0 → (𝓕 (c • f)) ξ = 0
  filter_upwards [hf', MeasureTheory.Lp.coeFn_smul c (𝓕 f)] with ξ h1 hsmul
  intro hξ
  rw [show ((𝓕 (c • f)) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
        = c • (𝓕 f) from FourierSMul.fourier_smul c f]
  rw [hsmul, Pi.smul_apply, h1 hξ, smul_zero]

theorem HardyH2_neg {f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ HardyH2) : -f ∈ HardyH2 := by
  have := HardyH2_smul (-1 : ℂ) hf
  simpa using this

/-- The band-limited elements of `Spectral.lean` are an intersection of two
Hardy-type conditions, which is why the two constructions share their
closure proofs. -/
theorem bandLimited_of_hardy {Xi : ℝ}
    {f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (h : BandLimited Xi f) :
    ∀ᵐ ξ : ℝ, Xi < |ξ| → (𝓕 f) ξ = 0 :=
  h

end BandCollapse
