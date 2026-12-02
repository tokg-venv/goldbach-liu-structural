import Mathlib

/-!
# Lemma 3.4 of Li--Liu: definitions and the cited inputs

The paper's Lemma 3.4 (under GRH(N)) states, for χ ∈ X_N^-,

  (3.6)  Z_χ(s) = Σ_γ (1/(s - iγ_χ) - 1/(3/2 - iγ_χ)),   Re s > 0,
  (3.7)  e_χ(u) = Σ_{p|N, p∤d_χ} χ*(p) log p / (p^u - χ*(p)),
  (3.8)  g_χ(s) = Z_χ(s) + (L'/L)(2,χ) - ½[Γ'/Γ(3/4+s/2) - Γ'/Γ(3/2)]
                   + e_χ(1/2+s) - e_χ(2),
  (3.9)  g_χ(σ+it) ≪_I log²N · (|t|+2)   (σ ∈ I ⊂ (0,∞), t ∈ ℝ),

where χ* is the primitive character inducing χ, γ_χ runs over the imaginary parts of the
nontrivial zeros of L(·,χ*) (with multiplicity) and g_χ(s) = (L'/L)(1/2+s, χ).

The paper proves (3.8) from Lemma 3.3, which it *cites* to [7]:

  (3.4)  (Λ'/Λ)(u,χ*) - (Λ'/Λ)(u₀,χ*) = Σ_ρ (1/(u-ρ) - 1/(u₀-ρ)),
  (3.5)  #{ρ : t ≤ Im ρ < t+1} ≪ log d_χ (|t|+2),

for the *completed* primitive L-function Λ(u) = (d_χ/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*).
This module only contains the definitions and the hypothesis bundles corresponding to
Lemma 3.3 (plus the standard Stirling bound for Γ'/Γ); the consequences (3.6)/(3.8)/(3.9)
are proved in the following modules, so that every remaining assumption is explicit.
-/

namespace BandCollapse

open scoped BigOperators
open Filter

/-- The conductor of a nontrivial Dirichlet character is nonzero. -/
instance instNeZeroConductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩

/-- Γ′/Γ, as a function of a complex variable. -/
noncomputable def GammaLogDeriv (s : ℂ) : ℂ := logDeriv Complex.Gamma s

/-- The primitive character inducing `χ`. -/
noncomputable def primChar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter

/-- The completed primitive L-function of the paper (equation before Lemma 3.3):
`Λ(u) = (d_χ/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*)`. -/
noncomputable def completedPrimitiveL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : ℂ) : ℂ :=
  (((χ.conductor : ℂ) / (Real.pi : ℂ)) ^ ((u + 1) / 2)) *
    Complex.Gamma ((u + 1) / 2) * DirichletCharacter.LFunction χ.primitiveCharacter u

/-- `e_χ(u)` of (3.7): the Euler-factor correction from the inducing character. -/
noncomputable def echi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℂ) : ℂ := by
  classical
  exact ∑ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor),
    (χ.primitiveCharacter (p : ZMod χ.conductor)) * (Real.log p : ℂ) /
      ((p : ℂ) ^ u - χ.primitiveCharacter (p : ZMod χ.conductor))

/-- `Z_χ` of (3.6), built from an enumeration `γ : ℤ → ℝ` of the imaginary parts of the
nontrivial zeros of the primitive L-function (with multiplicity). -/
noncomputable def Zchi (γ : ℤ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, ((s - (γ n : ℂ) * Complex.I)⁻¹ -
    ((3 / 2 : ℂ) - (γ n : ℂ) * Complex.I)⁻¹)

/-- A two-sided enumeration (with multiplicity) of the nontrivial zeros of the primitive
L-function `L(·,χ*)` by their imaginary parts, together with the zero-count bound (3.5). -/
structure ZeroEnumeration {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) where
  /-- Imaginary parts of the nontrivial zeros, enumerated with multiplicity. -/
  γ : ℤ → ℝ
  /-- The enumeration is monotone. -/
  monotone : Monotone γ
  tendsto_atBot : Tendsto γ atBot atBot
  tendsto_atTop : Tendsto γ atTop atTop
  /-- Every entry is an actual zero of the primitive L-function. -/
  zero_mem : ∀ n : ℤ,
    DirichletCharacter.LFunction χ.primitiveCharacter (1 / 2 + (γ n : ℂ) * Complex.I) = 0
  /-- Every nontrivial zero is listed (up to the strip `0 < Re s < 1`). -/
  zero_complete : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction χ.primitiveCharacter s = 0 →
      ∃ n : ℤ, s = 1 / 2 + (γ n : ℂ) * Complex.I
  /-- (3.5): each unit strip `[t, t+1)` is finite and its cardinal is
  `O(log (d_χ (|t|+2)))`.  (Stating finiteness explicitly matters: `Set.ncard` is `0`
  for infinite sets, so a bare `ncard` bound would be vacuous for a bad enumeration.) -/
  strip_card_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ s : Finset ℤ,
    (∀ n : ℤ, n ∈ s ↔ t ≤ γ n ∧ γ n < t + 1) ∧
      (s.card : ℝ) ≤ C * Real.log ((χ.conductor : ℝ) * (|t| + 2))

/-- The two analytic inputs of Lemma 3.3 (cited to [7] in the paper), plus the standard
Stirling bound for `Γ'/Γ`.  This is the *only* remaining assumption of Lemma 3.4. -/
structure Lemma33Data {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (Z : ZeroEnumeration χ) : Prop where
  /-- (3.4): the Mittag-Leffler expansion of `Λ'/Λ` over the zeros. -/
  mittag_leffler : ∀ u u₀ : ℂ, (1 / 2 : ℝ) < u.re → (1 / 2 : ℝ) < u₀.re →
    (∀ n : ℤ, u ≠ 1 / 2 + (Z.γ n : ℂ) * Complex.I) →
    (∀ n : ℤ, u₀ ≠ 1 / 2 + (Z.γ n : ℂ) * Complex.I) →
    logDeriv (fun x => completedPrimitiveL χ x) u -
        logDeriv (fun x => completedPrimitiveL χ x) u₀
      = ∑' n : ℤ, ((u - (1 / 2 + (Z.γ n : ℂ) * Complex.I))⁻¹ -
          (u₀ - (1 / 2 + (Z.γ n : ℂ) * Complex.I))⁻¹)
  /-- Stirling: `Γ'/Γ(3/4+s/2) - Γ'/Γ(3/2) = O_I(log(|t|+2))` on a compact strip. -/
  gamma_stirling : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 0 ≤ C ∧
    ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) -
        GammaLogDeriv (3 / 2)‖ ≤ C * Real.log (|t| + 2)

end BandCollapse