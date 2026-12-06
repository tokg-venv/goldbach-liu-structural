/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourKernelBlocks
import Hexagon
import KModelContinuation

set_option autoImplicit false

/-!
# The closed-form interface for the corrected K-block theorem

The paper's Appendix app:K proves the exact closed form

  <K_N h,h> = sum_{k>=1} Sfrak(kN) F_h(kN)

for every band-limited contour element h, where F_h is the sesquilinear
single-scale model of the appendix.  Its support property
supp F_h subset [0, 2 e^Xi] then gives Theorem 3.2 (vanishing under e^Xi <= N/2),
because kN >= N > 2 e^Xi for every k >= 1.

This file records the logical part of that argument in Lean, independent of
the analytic construction of F_h:

* KAppendixData bundles an abstract F : R -> C with the two properties used
  downstream (support and closed form);
* KquadFormBlock_eq_zero_of_appendix proves that such data forces the K-block
  quadratic form to vanish on the band-limited class;
* KquadFormBlock_zero_on_band_of_appendix packages the result in the exact
  shape expected by ContourFinal.T_N_quadForm_vanishes_on_band.

What is not done here: constructing F_h from the paper's contour integrals
and proving the closed form.  That is the analytic content of the appendix
(eta-scale identity, Mellin inversion, contour shift, sharpness, H^2
extension) and is the remaining formalisation target.  This file makes that
target a precise Lean statement rather than the old opaque hypothesis hKvan.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace BandCollapse

/-- The two properties of the paper's F_h that are used to deduce Theorem 3.2. -/
structure KAppendixData (N : ℕ) (α β : ℝ) (Ξ : ℝ) : Type where
  /-- The sesquilinear single-scale model F_h of Appendix app:K. -/
  F : ℝ → ℂ
  /-- F_h is supported in [0, 2 e^Xi] (Appendix app:K, Proposition 1); for the
  closed-form vanishing argument only the upper bound is needed. -/
  support : ∀ A : ℝ, F A ≠ 0 → A ≤ 2 * Real.exp Ξ
  /-- The exact closed form of Appendix app:K, Theorem 1. -/
  closed_form : ∀ h : ContourFun,
    KquadFormBlock N α β h
      = ∑' k : ℕ,
          (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ))

/-- The abstract closed-form statement, for use as an explicit hypothesis. -/
def KClosedFormIdentity (N : ℕ) (α β Ξ : ℝ) : Prop :=
  ∃ F : ℝ → ℂ,
    (∀ A : ℝ, F A ≠ 0 → A ≤ 2 * Real.exp Ξ) ∧
    (∀ h : ContourFun,
      KquadFormBlock N α β h
        = ∑' k : ℕ,
            (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ)))

/-- A closed-form identity gives the bundle used by the vanishing argument. -/
noncomputable def KClosedFormIdentity.toData {N : ℕ} {α β Ξ : ℝ}
    (h : KClosedFormIdentity N α β Ξ) : KAppendixData N α β Ξ :=
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- **From the closed form to K-block vanishing.**  If 2M < N and
e^Xi <= M, then every scale kN (k >= 1) lies beyond the support [0, 2 e^Xi]
of F_h, so the closed-form series is identically zero. -/
theorem KquadFormBlock_eq_zero_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixData N α β Ξ)
    (h : ContourFun) (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    KquadFormBlock N α β h = 0 := by
  rw [D.closed_form h]
  have hterm : ∀ k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)) = 0 := by
    intro k
    by_contra hne
    have hFne : D.F ((((k + 1) * N : ℕ) : ℝ)) ≠ 0 := by
      intro hF0
      exact hne (by rw [hF0, mul_zero])
    have hsupp := D.support _ hFne
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hge : (N : ℝ) ≤ (((k + 1) * N : ℕ) : ℝ) := by
      have hnat : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k)
      exact_mod_cast hnat
    have h2M : (2 : ℝ) * (M : ℝ) < (N : ℝ) := by exact_mod_cast hM
    have hexp : (2 : ℝ) * Real.exp Ξ ≤ 2 * (M : ℝ) := by
      nlinarith [B.expM]
    have hgt : (2 : ℝ) * Real.exp Ξ < (((k + 1) * N : ℕ) : ℝ) := by
      linarith
    linarith [hsupp]
  have hsum : (∑' k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ))) = 0 := by
    rw [show (∑' k : ℕ,
        (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)))
        = ∑' k : ℕ, (0 : ℂ) from tsum_congr hterm]
    exact tsum_zero
  exact hsum

/-- **The K-block vanishes on the band-limited class**, packaged in the exact
shape of the hKvan hypothesis of ContourFinal. -/
theorem KquadFormBlock_zero_on_band_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixData N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0 :=
  fun h B => KquadFormBlock_eq_zero_of_appendix hN0 hM D h B

/-- **hKvan from a closed-form identity.** -/
theorem KquadFormBlock_zero_on_band_of_closedForm
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (hclosed : KClosedFormIdentity N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0 :=
  KquadFormBlock_zero_on_band_of_appendix hN0 hM hclosed.toData

/-! ## The continued K block

The definition KquadFormBlock above uses KModel.KN, whose SN factor is the density
series (2.10).  That series is only summable for Re w > 1; on the contour
Re w <= 1/4 Lean's tsum is 0, so KquadFormBlock is vacuous there
(KModelVacuity).  Appendix app:K works instead with the meromorphic continuation
(2.12), which is KModelContinuation.KNc.  We therefore introduce the continued K-block
kernel and quadratic form, and state the closed-form target for that object. -/

/-- The continued K-block kernel -K_N(s, conj z)/((1+s)(1+conj z)) using (2.12). -/
noncomputable def KkernelC (N : ℕ) (s z : ℂ) : ℂ :=
  -KNc N s (starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))

/-- The continued K-block quadratic form. -/
noncomputable def KquadFormBlockC (N : ℕ) (α β : ℝ) (h : ContourFun) : ℂ :=
  TquadFormKernel (fun s z => KkernelC N s z) α β h

/-- The closed-form data for the continued K block (the actual target of Appendix app:K). -/
structure KAppendixDataC (N : ℕ) (α β : ℝ) (Ξ : ℝ) : Type where
  F : ℝ → ℂ
  support : ∀ A : ℝ, F A ≠ 0 → A ≤ 2 * Real.exp Ξ
  closed_form : ∀ h : ContourFun,
    KquadFormBlockC N α β h
      = ∑' k : ℕ,
          (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ))

/-- The closed-form existence statement for the continued K block. -/
def KClosedFormIdentityC (N : ℕ) (α β Ξ : ℝ) : Prop :=
  ∃ F : ℝ → ℂ,
    (∀ A : ℝ, F A ≠ 0 → A ≤ 2 * Real.exp Ξ) ∧
    (∀ h : ContourFun,
      KquadFormBlockC N α β h
        = ∑' k : ℕ,
            (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ)))

/-- A closed-form identity for the continued block gives the data bundle. -/
noncomputable def KClosedFormIdentityC.toData {N : ℕ} {α β Ξ : ℝ}
    (h : KClosedFormIdentityC N α β Ξ) : KAppendixDataC N α β Ξ :=
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- **Vanishing of the continued K block from its closed form.** -/
theorem KquadFormBlockC_eq_zero_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixDataC N α β Ξ)
    (h : ContourFun) (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    KquadFormBlockC N α β h = 0 := by
  rw [D.closed_form h]
  have hterm : ∀ k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)) = 0 := by
    intro k
    by_contra hne
    have hFne : D.F ((((k + 1) * N : ℕ) : ℝ)) ≠ 0 := by
      intro hF0
      exact hne (by rw [hF0, mul_zero])
    have hsupp := D.support _ hFne
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hge : (N : ℝ) ≤ (((k + 1) * N : ℕ) : ℝ) := by
      have hnat : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k)
      exact_mod_cast hnat
    have h2M : (2 : ℝ) * (M : ℝ) < (N : ℝ) := by exact_mod_cast hM
    have hexp : (2 : ℝ) * Real.exp Ξ ≤ 2 * (M : ℝ) := by
      nlinarith [B.expM]
    have hgt : (2 : ℝ) * Real.exp Ξ < (((k + 1) * N : ℕ) : ℝ) := by
      linarith
    linarith [hsupp]
  have hsum : (∑' k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ))) = 0 := by
    rw [show (∑' k : ℕ,
        (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)))
        = ∑' k : ℕ, (0 : ℂ) from tsum_congr hterm]
    exact tsum_zero
  exact hsum

/-- The continued K block vanishes on the band-limited class. -/
theorem KquadFormBlockC_zero_on_band_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixDataC N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlockC N α β h = 0 :=
  fun h B => KquadFormBlockC_eq_zero_of_appendix hN0 hM D h B

/-! ## Appendix app:K definitions: the band profile and the single-scale model

The analytic content of Appendix app:K starts from a smooth compactly supported profile
hhat supported in [-Xi, Xi].  The two line functionals L^+ and L^- are the contour
integrals of the paper; I_1 and I_3 are the two Euler-integral pieces of the single-scale
quadratic form, and F_h = 2 Re I_1 - I_3 is the sesquilinear single-scale model.

These are definitions only: the analytic properties (convergence, smoothness, support,
mean zero) are the content of the next formalisation stages. -/

/-- A smooth compactly supported band profile supported in [-Xi, Xi]. -/
structure AppendixProfile (Ξ : ℝ) (hhat : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) hhat
  compact : HasCompactSupport hhat
  support : ∀ ξ : ℝ, Ξ < |ξ| → hhat ξ = 0

/-- The line functional L^+_x of Appendix app:K. -/
noncomputable def Lplus (Ξ α β : ℝ) (hhat : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * (x : ℂ) *
    ∑ σ ∈ ({α, β} : Finset ℝ),
      ∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
        hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)

/-- The line functional L^-_x = conj(L^+_x), implemented with the conjugated profile. -/
noncomputable def Lminus (Ξ α β : ℝ) (hhat : ℝ → ℂ) (x : ℝ) : ℂ :=
  Lplus Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) x

/-- The first Euler-integral piece I_1^h(A) of Appendix app:K. -/
noncomputable def I1 (Ξ α β : ℝ) (hhat : ℝ → ℂ) (A : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    ((x : ℂ) ^ (-(1 / 2 : ℂ)) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))
      * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (x + A)

/-- The second Euler-integral piece I_3^h(A) of Appendix app:K. -/
noncomputable def I3 (Ξ α β : ℝ) (hhat : ℝ → ℂ) (A : ℝ) : ℂ :=
  ∫ x in Set.Ioo (0 : ℝ) A,
    ((x : ℂ) ^ (-(1 / 2 : ℂ)) * ((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))
      * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x)

/-- The sesquilinear single-scale model F_h(A) = 2 Re I_1^h(A) - I_3^h(A). -/
noncomputable def Fh (Ξ α β : ℝ) (hhat : ℝ → ℂ) (A : ℝ) : ℝ :=
  2 * (I1 Ξ α β hhat A).re - (I3 Ξ α β hhat A).re

/-- **Support of the line functional**: L^+_x = 0 for x >= e^Xi, for nonnegative Xi.
This is the elementary support property used in Appendix app:K. -/
theorem Lplus_eq_zero_of_exp_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} {x : ℝ}
    (hΞ : 0 ≤ Ξ) (hx : Real.exp Ξ ≤ x) : Lplus Ξ α β hhat x = 0 := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos Ξ) hx
  have hlog : Ξ ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hle : -Real.log x ≤ Ξ := by linarith
  have hmin : min Ξ (-Real.log x) = -Real.log x := min_eq_right hle
  unfold Lplus
  rw [hmin]
  by_cases hlt : -Real.log x < -Ξ
  · have hempty : Set.Icc (-Ξ) (-Real.log x) = (∅ : Set ℝ) :=
      Set.Icc_eq_empty_of_lt hlt
    simp [hempty]
  · have heq : -Real.log x = -Ξ := by linarith
    have hsing : Set.Icc (-Ξ) (-Real.log x) = ({-Ξ} : Set ℝ) := by
      rw [heq, Set.Icc_self]
    rw [hsing]
    simp

/-- Support of L^-: it also vanishes for x >= e^Xi. -/
theorem Lminus_eq_zero_of_exp_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} {x : ℝ}
    (hΞ : 0 ≤ Ξ) (hx : Real.exp Ξ ≤ x) : Lminus Ξ α β hhat x = 0 := by
  unfold Lminus
  exact Lplus_eq_zero_of_exp_le hΞ hx

/-- I_1 vanishes for A >= e^Xi, because its integrand contains L^+_{x+A}. -/
theorem I1_eq_zero_of_exp_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} {A : ℝ}
    (hΞ : 0 ≤ Ξ) (hA : Real.exp Ξ ≤ A) : I1 Ξ α β hhat A = 0 := by
  unfold I1
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    have hge : Real.exp Ξ ≤ x + A := by linarith
    simp [Lplus_eq_zero_of_exp_le hΞ hge])

/-- I_3 vanishes for A >= 2 e^Xi: then for every x in (0,A) either x >= e^Xi
(so L^-_x = 0) or A - x >= e^Xi (so L^+_{A-x} = 0). -/
theorem I3_eq_zero_of_exp_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} {A : ℝ}
    (hΞ : 0 ≤ Ξ) (hA : 2 * Real.exp Ξ ≤ A) : I3 Ξ α β hhat A = 0 := by
  unfold I3
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
    have hx0 : (0 : ℝ) < x := hx.1
    by_cases hxe : Real.exp Ξ ≤ x
    · simp [Lminus_eq_zero_of_exp_le hΞ hxe]
    · have hxlt : x < Real.exp Ξ := by linarith
      have hge : Real.exp Ξ ≤ A - x := by linarith
      simp [Lplus_eq_zero_of_exp_le hΞ hge])

/-- **Support of F_h**: F_h(A) = 0 for A >= 2 e^Xi. -/
theorem Fh_eq_zero_of_exp_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} {A : ℝ}
    (hΞ : 0 ≤ Ξ) (hA : 2 * Real.exp Ξ ≤ A) : Fh Ξ α β hhat A = 0 := by
  unfold Fh
  have hexp : Real.exp Ξ ≤ A := by linarith [Real.exp_pos Ξ]
  rw [I1_eq_zero_of_exp_le hΞ hexp, I3_eq_zero_of_exp_le hΞ hA]
  simp

/-- **Support of the single-scale model** in the form used by the closed-form argument:
F_h(A) can be nonzero only for A <= 2 e^Xi. -/
theorem Fh_support_le {Ξ α β : ℝ} {hhat : ℝ → ℂ} (hΞ : 0 ≤ Ξ) :
    ∀ A : ℝ, Fh Ξ α β hhat A ≠ 0 → A ≤ 2 * Real.exp Ξ := by
  intro A hne
  by_contra hA
  have hA' : 2 * Real.exp Ξ < A := not_le.mp hA
  exact hne (Fh_eq_zero_of_exp_le hΞ (le_of_lt hA'))

/-- I_3 vanishes for A <= 0 (empty integration interval). -/
theorem I3_eq_zero_of_nonpos {Ξ α β : ℝ} {hhat : ℝ → ℂ} {A : ℝ} (hA : A ≤ 0) :
    I3 Ξ α β hhat A = 0 := by
  unfold I3
  have hempty : Set.Ioo (0 : ℝ) A = (∅ : Set ℝ) := Set.Ioo_eq_empty_of_le hA
  simp [hempty]

/-- Build the closed-form data bundle from the concrete model F_h, given the closed
form itself as an explicit hypothesis. -/
noncomputable def KAppendixDataC.ofFh {N : ℕ} {Ξ α β : ℝ} (hhat : ℝ → ℂ)
    (hΞ : 0 ≤ Ξ)
    (hclosed : ∀ h : ContourFun,
      KquadFormBlockC N α β h
        = ∑' k : ℕ,
            (singularSeries ((k + 1) * N) : ℂ) *
              ((Fh Ξ α β hhat ((((k + 1) * N : ℕ) : ℝ)) : ℝ) : ℂ)) :
    KAppendixDataC N α β Ξ where
  F := fun A => (Fh Ξ α β hhat A : ℂ)
  support := by
    intro A hne
    have hreal : Fh Ξ α β hhat A ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    exact Fh_support_le hΞ A hreal
  closed_form := hclosed

/-- **Vanishing of the continued K block from the closed-form identity, concrete form.** -/
theorem KquadFormBlockC_eq_zero_of_closedForm
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (hclosed : KClosedFormIdentityC N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlockC N α β h = 0 :=
  fun h B => KquadFormBlockC_eq_zero_of_appendix hN0 hM hclosed.toData h B


/-- Conjugating the profile conjugates one integral term of L^+. -/
theorem integral_star_profile {Ξ σ x : ℝ} (hhat : ℝ → ℂ) :
    (∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
        (starRingEnd ℂ) (hhat ξ) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ))
      = starRingEnd ℂ
          (∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
            hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) := by
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with ξ
  rw [map_mul]
  congr 1
  simp only [Complex.conj_ofReal]

/-- Conjugation identity: L^-_x = conj(L^+_x) for every profile and every x. -/
theorem Lminus_eq_conj_Lplus {Ξ α β : ℝ} (hhat : ℝ → ℂ) (x : ℝ) :
    Lminus Ξ α β hhat x = starRingEnd ℂ (Lplus Ξ α β hhat x) := by
  unfold Lminus Lplus
  simp only [map_mul]
  congr 1
  · simp
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    exact integral_star_profile hhat
/-- Substitution x -> a + b - x for set integrals over (a,b). -/
theorem setIntegral_Ioo_comp_sub (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, f (a + b - x)) = ∫ x in Set.Ioo a b, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (f := fun x => f (a + b - x)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo (f := f)]
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    (intervalIntegral.integral_comp_sub_left (f := f) (a := a) (b := b) (d := a + b))

/-- The half-power y^(-1/2) of a positive real is self-conjugate. -/
theorem star_cpow_neg_half {y : ℝ} (hy : 0 < y) :
    starRingEnd ℂ ((y : ℂ) ^ (-(1 / 2 : ℂ))) = (y : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h : (y : ℂ) ^ (-(1 / 2 : ℂ)) = ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow (x := y) (le_of_lt hy) (-(1 / 2 : ℝ))).symm
  rw [h]
  simp

/-- **Reality of I_3**: for A > 0, I_3(A) = conj(I_3(A)).  This uses the symmetry
x -> A - x of the interval (0,A) and the conjugation identity L^- = conj(L^+). -/
theorem I3_eq_conj {Ξ α β : ℝ} (hhat : ℝ → ℂ) {A : ℝ} (hA : 0 < A) :
    I3 Ξ α β hhat A = starRingEnd ℂ (I3 Ξ α β hhat A) := by
  unfold I3
  set g : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (-(1 / 2 : ℂ)) * ((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))
      * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x) with hg
  have hsym : ∀ x ∈ Set.Ioo (0 : ℝ) A, g (A - x) = starRingEnd ℂ (g x) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hAx0 : 0 < A - x := sub_pos.mpr hx.2
    have hLx : Lminus Ξ α β hhat x = starRingEnd ℂ (Lplus Ξ α β hhat x) :=
      Lminus_eq_conj_Lplus hhat x
    have hLAx : Lminus Ξ α β hhat (A - x)
        = starRingEnd ℂ (Lplus Ξ α β hhat (A - x)) :=
      Lminus_eq_conj_Lplus hhat (A - x)
    have hp1 : starRingEnd ℂ ((x : ℂ) ^ (-(1 / 2 : ℂ))) = (x : ℂ) ^ (-(1 / 2 : ℂ)) :=
      star_cpow_neg_half hx0
    have hp2 : starRingEnd ℂ (((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))
        = ((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) :=
      star_cpow_neg_half hAx0
    rw [hg]
    simp only [map_mul, sub_sub_cancel]
    have hLx' : starRingEnd ℂ (Lminus Ξ α β hhat x) = Lplus Ξ α β hhat x := by
      rw [hLx]
      simp
    rw [hp1, hp2, hLx', hLAx]
    ring
  have h1 : (∫ x in Set.Ioo (0 : ℝ) A, g (0 + A - x))
      = ∫ x in Set.Ioo (0 : ℝ) A, starRingEnd ℂ (g x) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simpa using hsym x hx
  have h2 : (∫ x in Set.Ioo (0 : ℝ) A, starRingEnd ℂ (g x))
      = starRingEnd ℂ (∫ x in Set.Ioo (0 : ℝ) A, g x) := by
    simpa using (integral_conj (μ := volume.restrict (Set.Ioo (0 : ℝ) A))
      (f := g))
  calc (∫ x in Set.Ioo (0 : ℝ) A, g x)
      = ∫ x in Set.Ioo (0 : ℝ) A, g (0 + A - x) := by
        simpa using (setIntegral_Ioo_comp_sub g (le_of_lt hA)).symm
    _ = ∫ x in Set.Ioo (0 : ℝ) A, starRingEnd ℂ (g x) := h1
    _ = starRingEnd ℂ (∫ x in Set.Ioo (0 : ℝ) A, g x) := h2

/-- **Linearity of L^+ in the profile**: L^+ is complex-linear. -/
theorem Lplus_smul {Ξ α β : ℝ} (hhat : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    Lplus Ξ α β (fun ξ => c * hhat ξ) x = c * Lplus Ξ α β hhat x := by
  unfold Lplus
  have hsum : (∑ σ ∈ ({α, β} : Finset ℝ),
      ∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
        (c * hhat ξ) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ))
      = c * ∑ σ ∈ ({α, β} : Finset ℝ),
        ∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
          hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hfun : (fun ξ : ℝ => (c * hhat ξ) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ))
        = fun ξ => c * (hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) := by
      funext ξ
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
  rw [hsum]
  ring

/-- **Antilinearity of L^- in the profile**: scaling the profile by c scales L^- by conj c. -/
theorem Lminus_smul {Ξ α β : ℝ} (hhat : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    Lminus Ξ α β (fun ξ => c * hhat ξ) x
      = starRingEnd ℂ c * Lminus Ξ α β hhat x := by
  unfold Lminus
  have hfun : (fun ξ : ℝ => starRingEnd ℂ (c * hhat ξ))
      = fun ξ => starRingEnd ℂ c * starRingEnd ℂ (hhat ξ) := by
    funext ξ
    simp
  rw [hfun, Lplus_smul]

/-- I_1 is invariant under unit rescaling of the profile. -/
theorem I1_smul_unit {Ξ α β : ℝ} (hhat : ℝ → ℂ) {c : ℂ}
    (hc : starRingEnd ℂ c * c = 1) (A : ℝ) :
    I1 Ξ α β (fun ξ => c * hhat ξ) A = I1 Ξ α β hhat A := by
  unfold I1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [Lminus_smul, Lplus_smul]
  set B : ℂ := (x : ℂ) ^ (-(1 / 2 : ℂ)) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) with hB
  change B * (starRingEnd ℂ c * Lminus Ξ α β hhat x)
      * (c * Lplus Ξ α β hhat (x + A))
    = B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (x + A)
  calc B * (starRingEnd ℂ c * Lminus Ξ α β hhat x) * (c * Lplus Ξ α β hhat (x + A))
      = (starRingEnd ℂ c * c) * (B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (x + A)) := by ring
    _ = B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (x + A) := by rw [hc, one_mul]

/-- I_3 is invariant under unit rescaling of the profile. -/
theorem I3_smul_unit {Ξ α β : ℝ} (hhat : ℝ → ℂ) {c : ℂ}
    (hc : starRingEnd ℂ c * c = 1) (A : ℝ) :
    I3 Ξ α β (fun ξ => c * hhat ξ) A = I3 Ξ α β hhat A := by
  unfold I3
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [Lminus_smul, Lplus_smul]
  set B : ℂ := (x : ℂ) ^ (-(1 / 2 : ℂ)) * ((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) with hB
  change B * (starRingEnd ℂ c * Lminus Ξ α β hhat x)
      * (c * Lplus Ξ α β hhat (A - x))
    = B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x)
  calc B * (starRingEnd ℂ c * Lminus Ξ α β hhat x) * (c * Lplus Ξ α β hhat (A - x))
      = (starRingEnd ℂ c * c) * (B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x)) := by ring
    _ = B * Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x) := by rw [hc, one_mul]

/-- **Phase invariance of the single-scale model**: F_h is unchanged when the profile is
multiplied by a unit complex number. -/
theorem Fh_smul_unit {Ξ α β : ℝ} (hhat : ℝ → ℂ) {c : ℂ}
    (hc : starRingEnd ℂ c * c = 1) (A : ℝ) :
    Fh Ξ α β (fun ξ => c * hhat ξ) A = Fh Ξ α β hhat A := by
  unfold Fh
  rw [I1_smul_unit hhat hc A, I3_smul_unit hhat hc A]

/-- L^+ of the conjugate profile is the conjugate of L^+. -/
theorem Lplus_conj_profile {Ξ α β : ℝ} (hhat : ℝ → ℂ) (x : ℝ) :
    Lplus Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) x
      = starRingEnd ℂ (Lplus Ξ α β hhat x) := by
  simpa [Lminus] using Lminus_eq_conj_Lplus hhat x

/-- L^- of the conjugate profile is L^+ of the original profile. -/
theorem Lminus_conj_profile {Ξ α β : ℝ} (hhat : ℝ → ℂ) (x : ℝ) :
    Lminus Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) x
      = Lplus Ξ α β hhat x := by
  unfold Lminus
  simp

/-- I_1 of the conjugate profile is the conjugate of I_1 (for A >= 0). -/
theorem I1_conj_profile {Ξ α β : ℝ} (hhat : ℝ → ℂ) {A : ℝ} (hA : 0 ≤ A) :
    I1 Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) A
      = starRingEnd ℂ (I1 Ξ α β hhat A) := by
  unfold I1
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hxAp : (0 : ℝ) < x + A := by linarith
  rw [Lminus_conj_profile, Lplus_conj_profile]
  simp only [map_mul]
  rw [star_cpow_neg_half hx0, star_cpow_neg_half hxAp]
  rw [show starRingEnd ℂ (Lminus Ξ α β hhat x) = Lplus Ξ α β hhat x by
    rw [Lminus_eq_conj_Lplus]
    simp]

/-- I_3 of the conjugate profile is the conjugate of I_3 (for A > 0). -/
theorem I3_conj_profile {Ξ α β : ℝ} (hhat : ℝ → ℂ) {A : ℝ} (hA : 0 < A) :
    I3 Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) A
      = starRingEnd ℂ (I3 Ξ α β hhat A) := by
  unfold I3
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : (0 : ℝ) < x := hx.1
  have hAx0 : (0 : ℝ) < A - x := sub_pos.mpr hx.2
  rw [Lminus_conj_profile, Lplus_conj_profile]
  simp only [map_mul]
  rw [star_cpow_neg_half hx0, star_cpow_neg_half hAx0]
  rw [show starRingEnd ℂ (Lminus Ξ α β hhat x) = Lplus Ξ α β hhat x by
    rw [Lminus_eq_conj_Lplus]
    simp]

/-- **The single-scale model is invariant under conjugation of the profile** (A > 0). -/
theorem Fh_conj_profile {Ξ α β : ℝ} (hhat : ℝ → ℂ) {A : ℝ} (hA : 0 < A) :
    Fh Ξ α β (fun ξ => starRingEnd ℂ (hhat ξ)) A = Fh Ξ α β hhat A := by
  unfold Fh
  rw [I1_conj_profile hhat (le_of_lt hA), I3_conj_profile hhat hA]
  simp

/-! ## Coefficient objects for the eta-scale identity (S2)

The eta-scale identity needs the Dirichlet coefficients b_m of P_N and c_l of eta P_N.
Here we record the coefficient definitions and the elementary values used at the start
of the identity; the analytic Dirichlet-series identities are the content of S2 proper. -/

/-- Coefficients of the Dirichlet eta function: eta(n) = (-1)^(n-1) for n >= 1. -/
noncomputable def etaCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1 : ℂ) ^ (n - 1)

/-- Coefficients b_m of P_N(w) = prod_{p>2, p nmid N} (1 + p^(-w)/(p-2)):
nonzero exactly on squarefree odd m coprime to N, where b_m = prod_{p|m} (p-2)^(-1). -/
noncomputable def PNcoeff (N m : ℕ) : ℂ :=
  if Squarefree m ∧ Odd m ∧ Nat.Coprime m N then
    ∏ p ∈ m.primeFactors, ((p : ℂ) - 2)⁻¹
  else 0

/-- Dirichlet coefficients c_l of eta P_N: the Dirichlet convolution of eta and b. -/
noncomputable def cCoeff (N l : ℕ) : ℂ :=
  ∑ d ∈ l.divisors, etaCoeff d * PNcoeff N (l / d)

theorem etaCoeff_zero : etaCoeff 0 = 0 := by
  simp [etaCoeff]

theorem etaCoeff_one : etaCoeff 1 = 1 := by
  simp [etaCoeff]

theorem etaCoeff_two : etaCoeff 2 = -1 := by
  norm_num [etaCoeff]

theorem PNcoeff_zero (N : ℕ) : PNcoeff N 0 = 0 := by
  simp [PNcoeff]

theorem PNcoeff_one (N : ℕ) : PNcoeff N 1 = 1 := by
  unfold PNcoeff
  simp

theorem cCoeff_one (N : ℕ) : cCoeff N 1 = 1 := by
  unfold cCoeff
  rw [Nat.divisors_one]
  simp [etaCoeff_one, PNcoeff_one]

/-- A prime is squarefree. -/
theorem prime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  have hq2 : q * q ≠ 1 := by nlinarith [hq.two_le]
  have heq : p = q * q := (hp.dvd_iff_eq hq2).mp hdvd
  have hqp : p = q :=
    (hp.dvd_iff_eq hq.one_lt.ne').mp (by rw [heq]; exact dvd_mul_right q q)
  rw [hqp] at heq
  nlinarith [hq.two_le]

/-- The local factor at a prime p > 2 not dividing N: b_p = 1/(p-2). -/
theorem PNcoeff_prime {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpN : ¬ p ∣ N) :
    PNcoeff N p = ((p : ℂ) - 2)⁻¹ := by
  have hsq : Squarefree p := prime_squarefree hp
  have hodd : Odd p := (hp.eq_two_or_odd').resolve_left hp2
  have hcop : Nat.Coprime p N := (hp.coprime_iff_not_dvd).mpr hpN
  unfold PNcoeff
  rw [if_pos ⟨hsq, hodd, hcop⟩]
  rw [hp.primeFactors]
  simp

/-- Prime powers p^v with v >= 2 have zero coefficient: b_{p^v} = 0. -/
theorem PNcoeff_prime_pow {p N v : ℕ} (hp : p.Prime) (hv : 2 ≤ v) :
    PNcoeff N (p ^ v) = 0 := by
  unfold PNcoeff
  rw [if_neg]
  intro h
  have hv0 : v ≠ 0 := by omega
  have hpow := (Nat.squarefree_pow_iff hp.ne_one hv0).mp h.1
  omega

/-- Even arguments have zero P_N coefficient. -/
theorem PNcoeff_two (N : ℕ) : PNcoeff N 2 = 0 := by
  unfold PNcoeff
  rw [if_neg]
  rintro ⟨-, ⟨k, hk⟩, -⟩
  omega

/-- The coefficient c_2 equals -1 (the eta sign), because b_2 = 0. -/
theorem cCoeff_two (N : ℕ) : cCoeff N 2 = -1 := by
  unfold cCoeff
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv]
  norm_num [etaCoeff_one, etaCoeff_two, PNcoeff_one, PNcoeff_two]


/-- Even arguments have zero P_N coefficient (general form). -/
theorem PNcoeff_even {N m : ℕ} (hm : Even m) : PNcoeff N m = 0 := by
  unfold PNcoeff
  rw [if_neg]
  rintro ⟨-, hodd, -⟩
  rcases hm with ⟨a, rfl⟩
  rcases hodd with ⟨b, hb⟩
  omega

/-- The eta coefficient at an odd prime is +1. -/
theorem etaCoeff_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : etaCoeff p = 1 := by
  have hodd : Odd p := (hp.eq_two_or_odd').resolve_left hp2
  rcases hodd with ⟨k, hk⟩
  unfold etaCoeff
  rw [if_neg hp.ne_zero]
  have hpk : p - 1 = 2 * k := by omega
  rw [hpk, pow_mul]
  norm_num

/-- Primitive value of c at an odd prime: c_p = b_p + 1. -/
theorem cCoeff_prime {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    cCoeff N p = PNcoeff N p + 1 := by
  unfold cCoeff
  rw [hp.divisors]
  have hnot : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simpa [eq_comm] using hp.ne_one
  rw [Finset.sum_insert hnot, Finset.sum_singleton]
  simp only [Nat.div_one, etaCoeff_one, PNcoeff_one, one_mul, etaCoeff_odd_prime hp hp2]
  rw [Nat.div_self hp.pos, PNcoeff_one]

/-- The eta coefficient at an odd positive integer is +1. -/
theorem etaCoeff_odd {n : ℕ} (hn : Odd n) : etaCoeff n = 1 := by
  rcases hn with ⟨k, hk⟩
  unfold etaCoeff
  rw [if_neg (by omega : n ≠ 0)]
  have hn1 : n - 1 = 2 * k := by omega
  rw [hn1, pow_mul]
  norm_num

/-- The eta coefficient at a positive even integer is -1. -/
theorem etaCoeff_even {n : ℕ} (hn : Even n) (h0 : n ≠ 0) : etaCoeff n = -1 := by
  rcases hn with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by rintro rfl; omega
  unfold etaCoeff
  rw [if_neg h0]
  have hn1 : n - 1 = 2 * (k - 1) + 1 := by omega
  rw [hn1, pow_succ, pow_mul]
  norm_num

/-- A helper: 2^m is even for m >= 1. -/
theorem even_two_pow {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ]
  exact ⟨2 ^ k, by ring⟩

/-- The local factor at powers of 2: c_{2^v} = -1 for v >= 1. -/
theorem cCoeff_prime_pow_two {N v : ℕ} (hv : 1 ≤ v) : cCoeff N (2 ^ v) = -1 := by
  unfold cCoeff
  rw [Nat.divisors_prime_pow Nat.prime_two v, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_range.mpr (by omega))]
  · have h0 : 2 ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    have he : Even (2 ^ v) := even_two_pow hv
    have hdiv : 2 ^ v / 2 ^ v = 1 := Nat.div_self (pow_pos (by norm_num) v)
    rw [hdiv, PNcoeff_one, etaCoeff_even he h0, mul_one]
  · intro b hb hbv
    have hb_le : b ≤ v := by
      have := Finset.mem_range.mp hb
      omega
    have hpos : 0 < v - b := by omega
    have hdiv : 2 ^ v / 2 ^ b = 2 ^ (v - b) :=
      Nat.pow_div (by omega) (by norm_num : (0 : ℕ) < 2)
    rw [hdiv, PNcoeff_even (even_two_pow hpos), mul_zero]

/-- Product of odd natural numbers is odd. -/
theorem odd_mul_nat {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨2 * x * y + x + y, ?_⟩
  rw [hx, hy]
  ring

/-- Powers of an odd natural number are odd. -/
theorem odd_pow_nat {a : ℕ} (ha : Odd a) (n : ℕ) : Odd (a ^ n) := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
      rw [pow_succ]
      exact odd_mul_nat ih ha

/-- The local factor at odd prime powers: c_{p^v} = 1 + b_p for v >= 1. -/
theorem cCoeff_prime_pow_odd {p N v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : 1 ≤ v) :
    cCoeff N (p ^ v) = 1 + PNcoeff N p := by
  unfold cCoeff
  rw [Nat.divisors_prime_pow hp v, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range v,
      etaCoeff (p ^ j) * PNcoeff N (p ^ v / p ^ j))
      = etaCoeff (p ^ (v - 1)) * PNcoeff N (p ^ v / p ^ (v - 1)) := by
    apply Finset.sum_eq_single (v - 1)
    · intro j hj hjne
      have hjlt : j < v := Finset.mem_range.mp hj
      have hdiff : 2 ≤ v - j := by omega
      have hdiv : p ^ v / p ^ j = p ^ (v - j) := Nat.pow_div (by omega) hp.pos
      rw [hdiv, PNcoeff_prime_pow hp hdiff, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum]
  have hoddp : Odd p := (hp.eq_two_or_odd').resolve_left hp2
  have hdiv_v : p ^ v / p ^ v = 1 := Nat.div_self (pow_pos hp.pos v)
  have hdiv_v1 : p ^ v / p ^ (v - 1) = p := by
    rw [Nat.pow_div (by omega) hp.pos, show v - (v - 1) = 1 by omega, pow_one]
  rw [hdiv_v, hdiv_v1, PNcoeff_one, etaCoeff_odd (odd_pow_nat hoddp v),
    etaCoeff_odd (odd_pow_nat hoddp (v - 1))]
  ring

/-- Multiplicativity of the P_N coefficients on coprime factors (in the
squarefree odd part coprime to N). -/
theorem PNcoeff_mul {N m n : ℕ} (hmn : Nat.Coprime m n)
    (hm : Squarefree m) (hn : Squarefree n) (hmo : Odd m) (hno : Odd n)
    (hmN : Nat.Coprime m N) (hnN : Nat.Coprime n N) :
    PNcoeff N (m * n) = PNcoeff N m * PNcoeff N n := by
  unfold PNcoeff
  have hsq : Squarefree (m * n) := (Nat.squarefree_mul hmn).mpr ⟨hm, hn⟩
  have hodd : Odd (m * n) := odd_mul_nat hmo hno
  have hcop : Nat.Coprime (m * n) N := (Nat.coprime_mul_iff_left).mpr ⟨hmN, hnN⟩
  rw [if_pos ⟨hsq, hodd, hcop⟩, if_pos ⟨hm, hmo, hmN⟩, if_pos ⟨hn, hno, hnN⟩]
  rw [hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]

/-- Real version of the P_N coefficients (the complex version is its coercion). -/
noncomputable def PNcoeffR (N m : ℕ) : ℝ :=
  if Squarefree m ∧ Odd m ∧ Nat.Coprime m N then
    ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)⁻¹
  else 0

/-- The complex coefficients PNcoeff are the coercions of the real coefficients PNcoeffR. -/
theorem PNcoeff_eq_ofReal (N m : ℕ) : PNcoeff N m = (PNcoeffR N m : ℂ) := by
  unfold PNcoeff PNcoeffR
  by_cases h : Squarefree m ∧ Odd m ∧ Nat.Coprime m N
  · rw [if_pos h, if_pos h]
    simp
  · rw [if_neg h, if_neg h]
    simp

theorem PNcoeffR_zero (N : ℕ) : PNcoeffR N 0 = 0 := by
  unfold PNcoeffR
  rw [if_neg]
  rintro ⟨hsq, -, -⟩
  exact not_squarefree_zero hsq

theorem PNcoeffR_one (N : ℕ) : PNcoeffR N 1 = 1 := by
  have h : (PNcoeffR N 1 : ℂ) = 1 := by
    rw [← PNcoeff_eq_ofReal]
    exact PNcoeff_one N
  exact Complex.ofReal_injective (by simpa using h)

theorem PNcoeffR_nonneg (N m : ℕ) : 0 ≤ PNcoeffR N m := by
  unfold PNcoeffR
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp2le : 2 ≤ p := hpp.two_le
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases h.2.1 with ⟨k, hk⟩
      rcases hpdvd with ⟨t, ht⟩
      omega
    have hp3 : 3 ≤ p := by omega
    have hpgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    exact inv_nonneg.mpr hpos.le
  · exact le_refl 0

/-- The real summatory function B(L) = sum_{m <= L} b_m. -/
noncomputable def BsumR (N L : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (L + 1), PNcoeffR N m

theorem BsumR_one (N : ℕ) : BsumR N 1 = 1 := by
  unfold BsumR
  have h : Finset.range (1 + 1) = ({0, 1} : Finset ℕ) := by decide
  rw [h]
  simp [PNcoeffR_zero, PNcoeffR_one]

theorem BsumR_nonneg (N L : ℕ) : 0 ≤ BsumR N L := by
  unfold BsumR
  apply Finset.sum_nonneg
  intro m hm
  exact PNcoeffR_nonneg N m

/-- Each real coefficient is at most 1: the product factors (p-2)^(-1) are <= 1 for p >= 3. -/
theorem PNcoeffR_le_one (N m : ℕ) : PNcoeffR N m ≤ 1 := by
  unfold PNcoeffR
  split_ifs with h
  · apply Finset.prod_le_one₀
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2le : 2 ≤ p := hpp.two_le
      have hpos : (0 : ℝ) ≤ (p : ℝ) - 2 := by
        have hpgt : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2le
        linarith
      exact inv_nonneg.mpr hpos
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        rcases h.2.1 with ⟨k, hk⟩
        rcases hpdvd with ⟨t, ht⟩
        omega
      have hp2le : 2 ≤ p := hpp.two_le
      have hp3 : 3 ≤ p := by omega
      have hone : (1 : ℝ) ≤ (p : ℝ) - 2 := by
        have hpgt : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      exact inv_le_one_of_one_le₀ hone
  · exact zero_le_one

/-- Trivial linear bound for B(L): each coefficient is in [0,1], so B(L) <= L+1. -/
theorem BsumR_le_length (N L : ℕ) : BsumR N L ≤ (L : ℝ) + 1 := by
  unfold BsumR
  calc (∑ m ∈ Finset.range (L + 1), PNcoeffR N m)
      ≤ ∑ m ∈ Finset.range (L + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact PNcoeffR_le_one N m
    _ = (Finset.range (L + 1)).card := by simp
    _ = (L : ℝ) + 1 := by simp

theorem BsumR_mono {N L L' : ℕ} (h : L ≤ L') : BsumR N L ≤ BsumR N L' := by
  unfold BsumR
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr (Nat.succ_le_succ h)
  · intro x hxL hxL'
    exact PNcoeffR_nonneg N x

/-- The polylogarithmic growth bound for B(L) used as the elementary external input
in the eta-scale identity: B(L) <= C (log(e(L+1)))^3 for all L. -/
def BsummatoryPolylog (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
    BsumR N L ≤ C * (Real.log (Real.exp 1 * ((L : ℝ) + 1))) ^ 3

/-- Complex version of the summatory function B(L). -/
noncomputable def Bsum (N L : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (L + 1), PNcoeff N m

/-- Bsum is the coercion of the real summatory function. -/
theorem Bsum_eq_ofReal (N L : ℕ) : Bsum N L = (BsumR N L : ℂ) := by
  unfold Bsum BsumR
  simp_rw [PNcoeff_eq_ofReal]
  push_cast
  rfl

theorem Lplus_zero_profile (Ξ α β : ℝ) (x : ℝ) :
    Lplus Ξ α β (fun _ => 0) x = 0 := by
  unfold Lplus
  simp

theorem Lminus_zero_profile (Ξ α β : ℝ) (x : ℝ) :
    Lminus Ξ α β (fun _ => 0) x = 0 := by
  unfold Lminus
  simp [Lplus_zero_profile]

theorem I1_zero_profile (Ξ α β : ℝ) (A : ℝ) :
    I1 Ξ α β (fun _ => 0) A = 0 := by
  simp [I1, Lminus_zero_profile, Lplus_zero_profile]

theorem I3_zero_profile (Ξ α β : ℝ) (A : ℝ) :
    I3 Ξ α β (fun _ => 0) A = 0 := by
  simp [I3, Lminus_zero_profile, Lplus_zero_profile]

theorem Fh_zero_profile (Ξ α β : ℝ) (A : ℝ) :
    Fh Ξ α β (fun _ => 0) A = 0 := by
  unfold Fh
  rw [I1_zero_profile, I3_zero_profile]
  simp

end BandCollapse