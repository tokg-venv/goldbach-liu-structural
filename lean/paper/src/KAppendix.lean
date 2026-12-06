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

/-- A smooth compactly supported profile has a uniform nonnegative norm bound. -/
theorem profile_bound {Ξ : ℝ} {hhat : ℝ → ℂ} (h : AppendixProfile Ξ hhat) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖hhat ξ‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- A uniform profile bound gives an explicit linear majorant for the line integral. -/
theorem norm_Lplus_le_of_bound {Ξ α β M : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hM : 0 ≤ M) (hbound : ∀ ξ, ‖hhat ξ‖ ≤ M) (x : ℝ) :
    ‖Lplus Ξ α β hhat x‖ ≤
      (Real.sqrt (2 * Real.pi) *
        (∑ σ ∈ ({α, β} : Finset ℝ), M * Real.exp (|1 + 2 * σ| * Ξ) * (2 * Ξ))) * |x| := by
  have hint (σ : ℝ) :
      ‖∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
          hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)‖ ≤
        M * Real.exp (|1 + 2 * σ| * Ξ) * (2 * Ξ) := by
    have hvol : volume.real (Set.Icc (-Ξ) (min Ξ (-Real.log x))) ≤ 2 * Ξ := by
      rw [Real.volume_real_Icc]
      exact max_le (by linarith [min_le_left Ξ (-Real.log x)]) (by positivity)
    refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) ?_).trans
      (mul_le_mul_of_nonneg_left hvol (by positivity))
    intro ξ hξ
    have hξabs : |ξ| ≤ Ξ := abs_le.mpr ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
    have hexp : (1 + 2 * σ) * ξ ≤ |1 + 2 * σ| * Ξ := calc
      (1 + 2 * σ) * ξ ≤ |(1 + 2 * σ) * ξ| := le_abs_self _
      _ = |1 + 2 * σ| * |ξ| := abs_mul _ _
      _ ≤ |1 + 2 * σ| * Ξ := mul_le_mul_of_nonneg_left hξabs (abs_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hbound _) (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le hM
  unfold Lplus
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_right_comm]
  gcongr
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hint σ)

/-- The positive line functional is bounded by a constant times the absolute scale. -/
theorem norm_Lplus_le {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Lplus Ξ α β hhat x‖ ≤ C * |x| := by
  obtain ⟨M, hM, hbound⟩ := profile_bound h
  refine ⟨_, ?_, norm_Lplus_le_of_bound (α := α) (β := β) hΞ hM hbound⟩
  positivity

/-- The conjugate line functional satisfies the same linear bound. -/
theorem norm_Lminus_le {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Lminus Ξ α β hhat x‖ ≤ C * |x| := by
  obtain ⟨C, hC, hplus⟩ := norm_Lplus_le (α := α) (β := β) hΞ h
  exact ⟨C, hC, fun x => by simpa [Lminus_eq_conj_Lplus] using hplus x⟩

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

/-- The positive line functional multiplied by the inverse square root of the
scale and extended by zero to nonpositive scales. The square root absorbs the
linear scale factor in the original line integral. -/
noncomputable def weightedLplus (Ξ α β : ℝ) (hhat : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt x : ℂ) *
    ∑ σ ∈ ({α, β} : Finset ℝ),
      ∫ ξ in (-Ξ)..(max (-Ξ) (-Real.log (max x (Real.exp (-Ξ))))),
        hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)

/-- The weighted line functional extends by zero at and below the origin. -/
theorem weightedLplus_eq_zero_of_nonpos {Ξ α β x : ℝ} {hhat : ℝ → ℂ} (hx : x ≤ 0) :
    weightedLplus Ξ α β hhat x = 0 := by
  simp [weightedLplus, Real.sqrt_eq_zero_of_nonpos hx]

/-- On positive scales the weighted line functional agrees with the original
functional times the power appearing in the two Euler integrals. -/
theorem weightedLplus_eq_cpow_mul {Ξ α β x : ℝ} {hhat : ℝ → ℂ} (hx : 0 < x) :
    weightedLplus Ξ α β hhat x = (x : ℂ) ^ (-(1 / 2 : ℂ)) * Lplus Ξ α β hhat x := by
  have hlog : -Real.log (max x (Real.exp (-Ξ))) = min Ξ (-Real.log x) := by
    by_cases hx' : x ≤ Real.exp (-Ξ)
    · have hle : Real.log x ≤ -Ξ := (Real.log_le_iff_le_exp hx).2 hx'
      rw [max_eq_right hx', Real.log_exp, neg_neg, min_eq_left (by linarith)]
    · have hle : -Ξ ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 (le_of_not_ge hx')
      rw [max_eq_left (le_of_not_ge hx'), min_eq_right (by linarith)]
  have hprimitive (f : ℝ → ℂ) (b : ℝ) :
      (∫ ξ in (-Ξ)..(max (-Ξ) b), f ξ) = ∫ ξ in Set.Icc (-Ξ) b, f ξ := by
    by_cases hb : -Ξ ≤ b
    · rw [max_eq_right hb, intervalIntegral.integral_of_le hb, integral_Icc_eq_integral_Ioc]
    · rw [max_eq_left (le_of_not_ge hb), intervalIntegral.integral_same,
        Set.Icc_eq_empty_of_lt (lt_of_not_ge hb), setIntegral_empty]
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hscale : (x : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) = (Real.sqrt x : ℂ) := calc
    _ = (x : ℂ) ^ (-(1 / 2 : ℂ) + 1) := by rw [Complex.cpow_add _ _ hxC, Complex.cpow_one]
    _ = (x : ℂ) ^ (1 / 2 : ℂ) := by norm_num
    _ = (Real.sqrt x : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
      push_cast
      rfl
  simp only [weightedLplus, Lplus, hlog, hprimitive, ← hscale]
  ring

/-- The square-root factor and the clipped primitive make the weighted line
functional continuous, including at the origin and at the support endpoints. -/
theorem continuous_weightedLplus {Ξ α β : ℝ} {hhat : ℝ → ℂ} (h : AppendixProfile Ξ hhat) :
    Continuous (weightedLplus Ξ α β hhat) := by
  have hu : Continuous (fun x : ℝ => max (-Ξ) (-Real.log (max x (Real.exp (-Ξ))))) := by
    refine continuous_const.max (((continuous_id.max continuous_const).log ?_).neg)
    intro x
    exact ((Real.exp_pos _).trans_le (le_max_right x _)).ne'
  have hprim (σ : ℝ) :
      Continuous (fun y : ℝ =>
        ∫ ξ in (-Ξ)..y, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) := by
    have hf : Continuous (fun ξ : ℝ => hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) :=
      h.smooth.continuous.mul (by fun_prop)
    exact intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _
  unfold weightedLplus
  exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).mul
    (continuous_finsetSum _ fun σ _ => (hprim σ).comp hu)

/-- The weight vanishes whenever its positive scale is beyond the band edge. -/
theorem weightedLplus_eq_zero_of_exp_le {Ξ α β x : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hx : Real.exp Ξ ≤ x) : weightedLplus Ξ α β hhat x = 0 := by
  rw [weightedLplus_eq_cpow_mul ((Real.exp_pos Ξ).trans_le hx), Lplus_eq_zero_of_exp_le hΞ hx,
    mul_zero]

/-- The weighted line functional has support in the same bounded scale interval. -/
theorem weightedLplus_hasCompactSupport {Ξ α β : ℝ} {hhat : ℝ → ℂ} (hΞ : 0 ≤ Ξ) :
    HasCompactSupport (weightedLplus Ξ α β hhat) := by
  have hs : Function.support (weightedLplus Ξ α β hhat) ⊆ Set.Icc 0 (Real.exp Ξ) := by
    intro x hx
    change weightedLplus Ξ α β hhat x ≠ 0 at hx
    exact ⟨le_of_not_gt fun h => hx (weightedLplus_eq_zero_of_nonpos h.le),
      le_of_not_gt fun h => hx (weightedLplus_eq_zero_of_exp_le hΞ h.le)⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

private theorem integrable_conj_weightedLplus_mul {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun x => starRingEnd ℂ (weightedLplus Ξ α β hhat x) * g x) := by
  have hs : Function.support (fun x => starRingEnd ℂ (weightedLplus Ξ α β hhat x)) =
      Function.support (weightedLplus Ξ α β hhat) := by
    ext x
    simp [Function.mem_support]
  have hc : HasCompactSupport (fun x => starRingEnd ℂ (weightedLplus Ξ α β hhat x)) := by
    simpa only [HasCompactSupport, tsupport, hs] using
      (weightedLplus_hasCompactSupport (α := α) (β := β) (hhat := hhat) hΞ)
  have hcont := (Complex.continuous_conj.comp (continuous_weightedLplus (α := α) (β := β) h)).mul hg
  exact hcont.integrable_of_hasCompactSupport hc.mul_right

private theorem weightedLplus_product {Ξ α β x y : ℝ} {hhat : ℝ → ℂ}
    (hx : 0 < x) (hy : 0 < y) :
    starRingEnd ℂ (weightedLplus Ξ α β hhat x) * weightedLplus Ξ α β hhat y =
      ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-(1 / 2 : ℂ))) *
        Lminus Ξ α β hhat x * Lplus Ξ α β hhat y := by
  rw [weightedLplus_eq_cpow_mul hx, weightedLplus_eq_cpow_mul hy, map_mul, star_cpow_neg_half hx,
    ← Lminus_eq_conj_Lplus]
  ring

/-- The full integrand of I₁ is integrable for every nonnegative scale shift. -/
theorem integrableOn_I1_integrand {Ξ α β A : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) (hA : 0 ≤ A) :
    IntegrableOn (fun x : ℝ =>
      ((x : ℂ) ^ (-(1 / 2 : ℂ)) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) *
        Lminus Ξ α β hhat x * Lplus Ξ α β hhat (x + A)) (Set.Ioi 0) := by
  have hg := (continuous_weightedLplus (α := α) (β := β) h).comp
    (continuous_id.add (continuous_const (y := A)))
  refine (integrable_conj_weightedLplus_mul (α := α) (β := β) hΞ h hg).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  exact weightedLplus_product hx (add_pos_of_pos_of_nonneg hx hA)

/-- The full integrand of I₃ is integrable, including both endpoints of the
positive scale interval where the individual power factors are singular. -/
theorem integrableOn_I3_integrand {Ξ α β A : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    IntegrableOn (fun x : ℝ =>
      ((x : ℂ) ^ (-(1 / 2 : ℂ)) * ((A - x : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) *
        Lminus Ξ α β hhat x * Lplus Ξ α β hhat (A - x)) (Set.Ioo 0 A) := by
  have hg := (continuous_weightedLplus (α := α) (β := β) h).comp
    ((continuous_const (y := A)).sub continuous_id)
  refine (integrable_conj_weightedLplus_mul (α := α) (β := β) hΞ h hg).integrableOn.congr_fun ?_ measurableSet_Ioo
  intro x hx
  exact weightedLplus_product hx.1 (sub_pos.mpr hx.2)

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

/-- The shifted product of the weighted profile gives I₁ on nonnegative scales. -/
theorem I1_eq_integral_weightedLplus {Ξ α β A : ℝ} {hhat : ℝ → ℂ} (hA : 0 ≤ A) :
    I1 Ξ α β hhat A =
      ∫ x : ℝ, starRingEnd ℂ (weightedLplus Ξ α β hhat x) * weightedLplus Ξ α β hhat (x + A) := by
  unfold I1
  trans ∫ x in Set.Ioi (0 : ℝ),
    starRingEnd ℂ (weightedLplus Ξ α β hhat x) * weightedLplus Ξ α β hhat (x + A)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun x hx =>
      (weightedLplus_product hx (add_pos_of_pos_of_nonneg hx hA)).symm)
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [weightedLplus_eq_zero_of_nonpos (le_of_not_gt hx)]

/-- The reflected shifted product of the weighted profile gives I₃. -/
theorem I3_eq_integral_weightedLplus {Ξ α β A : ℝ} {hhat : ℝ → ℂ} :
    I3 Ξ α β hhat A =
      ∫ x : ℝ, starRingEnd ℂ (weightedLplus Ξ α β hhat x) * weightedLplus Ξ α β hhat (A - x) := by
  unfold I3
  trans ∫ x in Set.Ioo (0 : ℝ) A,
    starRingEnd ℂ (weightedLplus Ξ α β hhat x) * weightedLplus Ξ α β hhat (A - x)
  · exact setIntegral_congr_fun measurableSet_Ioo (fun x hx =>
      (weightedLplus_product hx.1 (sub_pos.mpr hx.2)).symm)
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases hx₀ : 0 < x
    · have hAx : A ≤ x := le_of_not_gt fun h => hx ⟨hx₀, h⟩
      simp [weightedLplus_eq_zero_of_nonpos (sub_nonpos.mpr hAx)]
    · simp [weightedLplus_eq_zero_of_nonpos (le_of_not_gt hx₀)]

private theorem continuous_integral_weightedLplus {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun A : ℝ => ∫ x : ℝ, starRingEnd ℂ (weightedLplus Ξ α β hhat x) * g A x) := by
  have hcont := continuous_weightedLplus (α := α) (β := β) h
  have hf : Continuous (Function.uncurry
      (fun A x => starRingEnd ℂ (weightedLplus Ξ α β hhat x) * g A x)) :=
    (Complex.continuous_conj.comp (hcont.comp continuous_snd)).mul hg
  have hparam := continuous_parametric_integral_of_continuous (μ := volume) hf
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.exp Ξ))
  refine hparam.congr fun A => setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  by_cases hx₀ : 0 ≤ x
  · have hxe : Real.exp Ξ ≤ x := (lt_of_not_ge fun hh => hx ⟨hx₀, hh⟩).le
    simp [weightedLplus_eq_zero_of_exp_le hΞ hxe]
  · simp [weightedLplus_eq_zero_of_nonpos (le_of_not_ge hx₀)]

/-- I₁ is continuous up to the origin from the right. -/
theorem continuousOn_I1 {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContinuousOn (I1 Ξ α β hhat) (Set.Ici 0) := by
  have hg : Continuous (Function.uncurry fun (A x : ℝ) => weightedLplus Ξ α β hhat (x + A)) :=
    (continuous_weightedLplus h).comp (continuous_snd.add continuous_fst)
  exact (continuous_integral_weightedLplus hΞ h hg).continuousOn.congr fun _ hA =>
    I1_eq_integral_weightedLplus hA

/-- I₃ is continuous across the origin as well as throughout the positive scales. -/
theorem continuous_I3 {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    Continuous (I3 Ξ α β hhat) := by
  have hg : Continuous (Function.uncurry fun (A x : ℝ) => weightedLplus Ξ α β hhat (A - x)) :=
    (continuous_weightedLplus h).comp (continuous_fst.sub continuous_snd)
  exact (continuous_integral_weightedLplus hΞ h hg).congr fun _ => I3_eq_integral_weightedLplus.symm

/-- The combined single-scale model is continuous on the nonnegative scales. -/
theorem continuousOn_Fh {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContinuousOn (Fh Ξ α β hhat) (Set.Ici 0) := by
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (continuousOn_I1 hΞ h))).sub (Complex.continuous_re.comp_continuousOn
      (continuous_I3 hΞ h).continuousOn)

private theorem intervalIntegral_profile_eq_zero {Ξ σ a b : ℝ} {hhat : ℝ → ℂ}
    (h : AppendixProfile Ξ hhat) (hab : a ≤ b)
    (hout : ∀ ξ ∈ Set.Ioo a b, Ξ < |ξ|) :
    (∫ ξ in a..b, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) = 0 := by
  calc
    _ = ∫ _ in a..b, (0 : ℂ) := intervalIntegral.integral_congr_Ioo_of_le hab
      (fun ξ hξ => by rw [h.support ξ (hout ξ hξ), zero_mul])
    _ = 0 := intervalIntegral.integral_zero

/-- The compactly supported profile lets the clipped set integral be written
as an oriented primitive at the original logarithmic endpoint. -/
theorem Lplus_eq_log_primitive {Ξ α β x : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    Lplus Ξ α β hhat x = (Real.sqrt (2 * Real.pi) : ℂ) * (x : ℂ) *
      ∑ σ ∈ ({α, β} : Finset ℝ),
        ∫ ξ in (-Ξ)..(-Real.log x), hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ) := by
  unfold Lplus
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  let b := -Real.log x
  let f := fun ξ : ℝ => hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)
  change (∫ ξ in Set.Icc (-Ξ) (min Ξ b), f ξ) = ∫ ξ in (-Ξ)..b, f ξ
  by_cases hb : b ≤ Ξ
  · rw [min_eq_right hb]
    by_cases hab : -Ξ ≤ b
    · rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    · have hba : b < -Ξ := lt_of_not_ge hab
      rw [Set.Icc_eq_empty_of_lt hba, setIntegral_empty, intervalIntegral.integral_symm b (-Ξ)]
      rw [intervalIntegral_profile_eq_zero (σ := σ) h hba.le]
      · simp
      · intro ξ hξ
        have hlt : Ξ < -ξ := by linarith [hξ.2]
        exact hlt.trans_le (neg_le_abs _)
  · have hab : -Ξ ≤ Ξ := by linarith
    have hb' : Ξ ≤ b := le_of_not_ge hb
    have hcont : Continuous f := h.smooth.continuous.mul (by fun_prop)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-Ξ) Ξ) (hcont.intervalIntegrable Ξ b)
    have hzero : (∫ ξ in Ξ..b, f ξ) = 0 :=
      intervalIntegral_profile_eq_zero h hb' (fun ξ hξ => hξ.1.trans_le (le_abs_self ξ))
    rw [hzero, add_zero] at hadd
    rw [min_eq_left hb', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hadd]

private theorem hasDerivAt_profile_primitive {Ξ σ y : ℝ} {hhat : ℝ → ℂ}
    (h : AppendixProfile Ξ hhat) :
    HasDerivAt (fun b : ℝ => ∫ ξ in (-Ξ)..b, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ))
      (hhat y * (Real.exp ((1 + 2 * σ) * y) : ℂ)) y := by
  have hf : Continuous (fun ξ : ℝ => hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) :=
    h.smooth.continuous.mul (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The unclipped primitive shows that L⁺ is smooth at every positive scale,
including the points at which the endpoints of its clipped integral change. -/
theorem contDiffOn_Lplus {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Lplus Ξ α β hhat) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => -Real.log x) (Set.Ioi 0) :=
    (Real.contDiffOn_log.mono (fun x hx => by
      simpa using (show 0 < x from hx).ne')).neg
  have hprim (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : ℝ => ∫ ξ in (-Ξ)..y, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) := by
    rw [contDiff_infty_iff_deriv]
    have hderiv (y : ℝ) := hasDerivAt_profile_primitive (σ := σ) (y := y) h
    refine ⟨fun y => (hderiv y).differentiableAt, ?_⟩
    have heq : deriv (fun y : ℝ => ∫ ξ in (-Ξ)..y, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) =
        fun y => hhat y * (Real.exp ((1 + 2 * σ) * y) : ℂ) :=
      funext fun y => (hderiv y).deriv
    rw [heq]
    exact h.smooth.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  refine (((contDiffOn_const (c := (Real.sqrt (2 * Real.pi) : ℂ))).mul
    Complex.ofRealCLM.contDiff.contDiffOn).mul
    (ContDiffOn.sum (s := ({α, β} : Finset ℝ)) (fun σ _ => (hprim σ).comp_contDiffOn hlog))).congr ?_
  intro x _
  exact Lplus_eq_log_primitive hΞ h

/-- The weighted line transform is injective at zero on smooth band profiles. -/
theorem weightedLplus_exists_ne_zero {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) (hne : hhat ≠ 0) :
    ∃ x, weightedLplus Ξ α β hhat x ≠ 0 := by
  by_contra! hzero
  let P (y : ℝ) : ℂ := ∑ σ ∈ ({α, β} : Finset ℝ),
    ∫ ξ in (-Ξ)..y, hhat ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)
  have hP (y : ℝ) : P y = 0 := by
    have hx := Real.exp_pos (-y)
    have hxC : (Real.exp (-y) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (show Real.sqrt (2 * Real.pi) ≠ 0 by positivity)
    have hw := hzero (Real.exp (-y))
    rw [weightedLplus_eq_cpow_mul hx, Lplus_eq_log_primitive hΞ h,
      Real.log_exp, neg_neg] at hw
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)))).resolve_left (mul_ne_zero hsqrt hxC)
  have hP0 : P = 0 := funext hP
  apply hne
  funext y
  have hderiv : HasDerivAt P
      (∑ σ ∈ ({α, β} : Finset ℝ), hhat y * (Real.exp ((1 + 2 * σ) * y) : ℂ)) y :=
    HasDerivAt.fun_sum fun σ _ => hasDerivAt_profile_primitive (σ := σ) h
  have hsum_zero := hderiv.deriv
  rw [hP0, show (0 : ℝ → ℂ) = fun _ => 0 from rfl, deriv_const] at hsum_zero
  rw [← Finset.mul_sum] at hsum_zero
  have hweight : 0 < ∑ σ ∈ ({α, β} : Finset ℝ), Real.exp ((1 + 2 * σ) * y) := by
    refine Finset.sum_pos' (fun σ _ => Real.exp_nonneg _) ?_
    exact ⟨α, by simp, Real.exp_pos _⟩
  have hweightC :
      (∑ σ ∈ ({α, β} : Finset ℝ), (Real.exp ((1 + 2 * σ) * y) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]
    exact_mod_cast hweight.ne'
  exact (mul_eq_zero.mp hsum_zero.symm).resolve_right hweightC

/-- A nonzero band profile gives strictly positive single-scale mass at zero. -/
theorem Fh_zero_pos {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) (hne : hhat ≠ 0) :
    0 < Fh Ξ α β hhat 0 := by
  let g := weightedLplus Ξ α β hhat
  obtain ⟨x, hx⟩ := weightedLplus_exists_ne_zero (α := α) (β := β) hΞ h hne
  have hcont : Continuous g := continuous_weightedLplus h
  have hint : Integrable (fun t => starRingEnd ℂ (g t) * g t) :=
    integrable_conj_weightedLplus_mul (α := α) (β := β) hΞ h hcont
  have hp : 0 < ∫ t : ℝ, (starRingEnd ℂ (g t) * g t).re := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := x)
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hcont).mul hcont)) hint.re ?_ ?_
    · intro t
      change 0 ≤ (starRingEnd ℂ (g t) * g t).re
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · change (starRingEnd ℂ (g x) * g x).re ≠ 0
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact fun hz => hx (Complex.normSq_eq_zero.mp hz)
  rw [Fh, I3_eq_zero_of_nonpos le_rfl, Complex.zero_re, sub_zero,
    I1_eq_integral_weightedLplus le_rfl]
  simp only [add_zero]
  have hre : (∫ t : ℝ, (starRingEnd ℂ (g t) * g t).re) =
      (∫ t : ℝ, starRingEnd ℂ (g t) * g t).re := by
    simpa only [RCLike.re_to_complex] using integral_re hint
  rw [hre] at hp
  exact mul_pos (by norm_num) hp

open scoped Convolution

private theorem shifted_product_eq_convolution (g k : ℝ → ℂ) (A : ℝ) :
    (∫ x : ℝ, starRingEnd ℂ (g x) * k (x + A)) =
      ((fun x => starRingEnd ℂ (g (-x))) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] k) A := by
  rw [convolution_def]
  simpa [sub_eq_add_neg, add_comm] using
    (integral_neg_eq_self (fun x : ℝ => starRingEnd ℂ (g x) * k (x + A)) volume).symm

private theorem integral_conj_mul_convolution {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ A : ℝ, ((fun x => starRingEnd ℂ (g x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) A) =
      (Complex.normSq (∫ x : ℝ, g x) : ℂ) := by
  have hgc : Integrable (fun x => starRingEnd ℂ (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  rw [integral_convolution (μ := volume) _ hgc hg, ContinuousLinearMap.mul_apply', integral_conj,
    Complex.normSq_eq_conj_mul_self]

private theorem integral_shifted_product_re {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ A in Set.Ioi (0 : ℝ), (∫ x : ℝ, starRingEnd ℂ (g x) * g (x + A)).re) =
      (1 / 2 : ℝ) * Complex.normSq (∫ x : ℝ, g x) := by
  let C (A : ℝ) : ℂ := ∫ x : ℝ, starRingEnd ℂ (g x) * g (x + A)
  have hgc : Integrable (fun x => starRingEnd ℂ (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have hC : Integrable C := by
    have heq : C = ((fun x => starRingEnd ℂ (g (-x))) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) :=
      funext (shifted_product_eq_convolution g g)
    rw [heq]
    exact hgc.comp_neg.integrable_convolution _ hg
  have hsym (A : ℝ) : C (-A) = starRingEnd ℂ (C A) := by
    unfold C
    rw [← integral_conj]
    calc
      _ = ∫ x : ℝ, starRingEnd ℂ (g (x + A)) * g x := by
        simpa using (integral_add_right_eq_self
          (μ := volume) (fun x : ℝ => starRingEnd ℂ (g x) * g (x + -A)) A).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [map_mul, mul_comm]
  have hreal : (∫ A : ℝ, (C A).re) = Complex.normSq (∫ x : ℝ, g x) := by
    have hInt : (∫ A : ℝ, C A) = (Complex.normSq (∫ x : ℝ, g x) : ℂ) := by
      simp_rw [show ∀ A, C A = _ from shifted_product_eq_convolution g g]
      rw [integral_convolution (μ := volume) _ hgc.comp_neg hg, ContinuousLinearMap.mul_apply',
        integral_neg_eq_self (fun x : ℝ => starRingEnd ℂ (g x)) volume,
        integral_conj, Complex.normSq_eq_conj_mul_self]
    simpa only [RCLike.re_to_complex, hInt, Complex.ofReal_re] using integral_re hC
  have habs : (fun A : ℝ => (C |A|).re) = fun A => (C A).re := by
    funext A
    by_cases hA : 0 ≤ A
    · rw [abs_of_nonneg hA]
    · rw [abs_of_neg (lt_of_not_ge hA), hsym]
      simp
  change (∫ A in Set.Ioi (0 : ℝ), (C A).re) = _
  have heq := integral_comp_abs (f := fun A : ℝ => (C A).re)
  change (∫ A : ℝ, (C |A|).re) = _ at heq
  rw [habs, hreal] at heq
  linarith

/-- On positive scales the mean of the real part of I₁ is half the squared
norm of the weighted profile integral. The two halves of the autocorrelation
are complex conjugates. -/
theorem integral_I1_re_eq_half_normSq {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    (∫ A in Set.Ioi (0 : ℝ), (I1 Ξ α β hhat A).re) =
      (1 / 2 : ℝ) * Complex.normSq (∫ x : ℝ, weightedLplus Ξ α β hhat x) := by
  have hg := (continuous_weightedLplus (α := α) (β := β) h).integrable_of_hasCompactSupport (μ := volume)
    (weightedLplus_hasCompactSupport hΞ)
  refine (setIntegral_congr_fun (μ := volume) measurableSet_Ioi ?_).trans
    (integral_shifted_product_re hg)
  intro A hA
  exact congrArg Complex.re (I1_eq_integral_weightedLplus (le_of_lt hA))

/-- I₃ has the full convolution mean, equal to the squared norm of the
weighted profile integral. -/
theorem integral_I3_eq_normSq {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    (∫ A in Set.Ioi (0 : ℝ), I3 Ξ α β hhat A) =
      (Complex.normSq (∫ x : ℝ, weightedLplus Ξ α β hhat x) : ℂ) := by
  have hg := (continuous_weightedLplus (α := α) (β := β) h).integrable_of_hasCompactSupport (μ := volume)
    (weightedLplus_hasCompactSupport hΞ)
  have hzero (A : ℝ) (hA : A ∉ Set.Ioi (0 : ℝ)) : I3 Ξ α β hhat A = 0 :=
    I3_eq_zero_of_nonpos (le_of_not_gt hA)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp_rw [I3_eq_integral_weightedLplus]
  exact integral_conj_mul_convolution hg

/-- The single-scale model has mean zero on the positive half-line. -/
theorem integral_Fh_eq_zero {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    (∫ A in Set.Ioi (0 : ℝ), Fh Ξ α β hhat A) = 0 := by
  let g := weightedLplus Ξ α β hhat
  have hg : Integrable g := (continuous_weightedLplus h).integrable_of_hasCompactSupport (μ := volume)
    (weightedLplus_hasCompactSupport hΞ)
  have hgc : Integrable (fun x => starRingEnd ℂ (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have hI1 : IntegrableOn (I1 Ξ α β hhat) (Set.Ioi 0) := by
    have hc := hgc.comp_neg.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg
    refine hc.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro A hA
    exact (shifted_product_eq_convolution g g A).symm.trans
      (I1_eq_integral_weightedLplus (le_of_lt hA)).symm
  have hI3 : Integrable (I3 Ξ α β hhat) := by
    rw [show I3 Ξ α β hhat =
      ((fun x => starRingEnd ℂ (g x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g)
      from funext fun A => I3_eq_integral_weightedLplus]
    exact hgc.integrable_convolution _ hg
  have hI3re : (∫ A in Set.Ioi (0 : ℝ), (I3 Ξ α β hhat A).re) =
      Complex.normSq (∫ x : ℝ, g x) := by
    simpa only [RCLike.re_to_complex, integral_I3_eq_normSq hΞ h, Complex.ofReal_re] using
      integral_re (hI3.integrableOn (s := Set.Ioi (0 : ℝ)))
  have hI1real : IntegrableOn (fun A => (I1 Ξ α β hhat A).re) (Set.Ioi 0) := hI1.re
  have hI3real : IntegrableOn (fun A => (I3 Ξ α β hhat A).re) (Set.Ioi 0) :=
    hI3.re.integrableOn
  unfold Fh
  rw [integral_sub (hI1real.const_mul 2) hI3real, integral_const_mul,
    integral_I1_re_eq_half_normSq hΞ h, hI3re]
  ring

/-- The weight is smooth at strictly positive scales. -/
theorem contDiffOn_weightedLplus {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weightedLplus Ξ α β hhat) (Set.Ioi 0) := by
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx => (show 0 < x from hx).ne'
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn hpow).mul (contDiffOn_Lplus (α := α) (β := β) hΞ h)).congr ?_
  intro x hx
  have hx₀ : 0 < x := hx
  rw [weightedLplus_eq_cpow_mul hx₀]
  have heq : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow hx₀.le]
    push_cast
    rfl
  exact congrArg (fun z : ℂ => z * Lplus Ξ α β hhat x) heq.symm

private theorem exists_smooth_weightedLplus_cutoff {Ξ α β a : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) (ha : 0 < a) :
    ∃ k : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      ∀ x, a ≤ x → k x = weightedLplus Ξ α β hhat x := by
  let R : ℝ := Real.exp Ξ
  have hR : 0 < R := Real.exp_pos Ξ
  let b : ContDiffBump (R + a) := ⟨R, R + a / 2, hR, by linarith⟩
  let g := weightedLplus Ξ α β hhat
  let k : ℝ → ℂ := fun x => (b x : ℂ) * g x
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x b.contDiffAt).mul
        ((contDiffOn_weightedLplus hΞ h).contDiffAt (Ioi_mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show x < a / 2 by linarith)] with y hy
      have hy' : y < a / 2 := hy
      have hby : b y = 0 := by
        apply b.zero_of_le_dist
        rw [Real.dist_eq, abs_of_nonpos (show y - (R + a) ≤ 0 by linarith)]
        change R + a / 2 ≤ _
        linarith
      simp [k, hby]
  have hkc : HasCompactSupport k := (weightedLplus_hasCompactSupport hΞ : HasCompactSupport g).mul_left
  refine ⟨k, hk, hkc, fun x hx => ?_⟩
  by_cases hy : R ≤ x
  · simp [k, g, weightedLplus_eq_zero_of_exp_le hΞ hy]
  have hb : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -R ≤ x - (R + a) ∧ x - (R + a) ≤ R
    exact ⟨by linarith, by linarith⟩
  simp [k, g, hb]

/-- I₁ is smooth at every positive scale. Locally in the shift, a smooth
cutoff removes the square-root endpoint from the translated factor. -/
theorem contDiffOn_I1 {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (I1 Ξ α β hhat) (Set.Ioi 0) := by
  intro A hA
  have hA₀ : 0 < A := hA
  let a : ℝ := A / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g := weightedLplus Ξ α β hhat
  obtain ⟨k, hk, hkc, hkg⟩ := exists_smooth_weightedLplus_cutoff (α := α) (β := β) hΞ h ha
  have hg : Integrable g := (continuous_weightedLplus h).integrable_of_hasCompactSupport
    (weightedLplus_hasCompactSupport hΞ)
  have hgc : Integrable (fun x => starRingEnd ℂ (g (-x))) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg).comp_neg
  have hconv := hkc.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hgc.locallyIntegrable hk
  apply (hconv.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Ioi_mem_nhds (show a < A by dsimp [a]; linarith)] with B hB
  have hB' : a < B := hB
  rw [I1_eq_integral_weightedLplus (ha.trans hB').le, ← shifted_product_eq_convolution g k]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ 0
  · simp [g, weightedLplus_eq_zero_of_nonpos hx]
  · have hAx : a ≤ x + B := by linarith [lt_of_not_ge hx]
    rw [hkg _ hAx]

/-- I₃ is smooth at positive scales. The two factors near the origin cannot
overlap at a shift larger than twice the cutoff scale. -/
theorem contDiffOn_I3 {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (I3 Ξ α β hhat) (Set.Ioi 0) := by
  intro A hA
  have hA₀ : 0 < A := hA
  let a : ℝ := A / 3
  have ha : 0 < a := by dsimp [a]; positivity
  let g := weightedLplus Ξ α β hhat
  obtain ⟨k, hk, hkc, hkg⟩ := exists_smooth_weightedLplus_cutoff (α := α) (β := β) hΞ h ha
  let r : ℝ → ℂ := fun x => g x - k x
  have hCg : Continuous g := continuous_weightedLplus h
  have hg : Integrable g := hCg.integrable_of_hasCompactSupport (weightedLplus_hasCompactSupport hΞ)
  have hgc : Integrable (fun x => starRingEnd ℂ (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have hr : Integrable r := hg.sub (hk.continuous.integrable_of_hasCompactSupport hkc)
  have hCkc : ContDiff ℝ (⊤ : ℕ∞) (fun x => starRingEnd ℂ (k x)) :=
    Complex.conjCLE.contDiff.comp hk
  have hkc' : HasCompactSupport (fun x => starRingEnd ℂ (k x)) := by
    exact hkc.comp_left (map_zero (starRingEnd ℂ))
  have hconv₁ := hkc.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hgc.locallyIntegrable hk
  have hconv₂ := hkc'.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℂ) hCkc hr.locallyIntegrable
  apply ((hconv₁.add hconv₂).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Ioi_mem_nhds (show 2 * a < A by dsimp [a]; linarith)] with B hB
  have hB' : 2 * a < B := hB
  have hkB : Continuous (fun x => k (B - x)) := hk.continuous.comp (continuous_const.sub continuous_id)
  have hi₁ := integrable_conj_weightedLplus_mul (α := α) (β := β) hΞ h hkB
  have hrB : Continuous (fun x => r (B - x)) :=
    (hCg.sub hk.continuous).comp (continuous_const.sub continuous_id)
  have hi₂ : Integrable (fun x => starRingEnd ℂ (k x) * r (B - x)) :=
    ((Complex.continuous_conj.comp hk.continuous).mul hrB).integrable_of_hasCompactSupport hkc'.mul_right
  change I3 Ξ α β hhat B =
    (((fun x => starRingEnd ℂ (g x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] k) B) +
    (((fun x => starRingEnd ℂ (k x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] r) B)
  rw [I3_eq_integral_weightedLplus, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_add hi₁ hi₂]
  apply integral_congr_ae
  filter_upwards with x
  change starRingEnd ℂ (g x) * g (B - x) =
    starRingEnd ℂ (g x) * k (B - x) + starRingEnd ℂ (k x) * (g (B - x) - k (B - x))
  by_cases hx : a ≤ x
  · rw [hkg x hx]
    ring
  · have hy : a ≤ B - x := by linarith
    rw [hkg (B - x) hy]
    ring

/-- All derivatives of the single-scale model exist at strictly positive scales. -/
theorem contDiffOn_Fh {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Fh Ξ α β hhat) (Set.Ioi 0) :=
  (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_I1 hΞ h))).sub
    (Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_I3 hΞ h))

/-- Every derivative vanishes at the upper support endpoint. -/
theorem iteratedDeriv_Fh_eq_zero_at_band_edge {Ξ α β : ℝ} {hhat : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (h : AppendixProfile Ξ hhat) (n : ℕ) :
    iteratedDeriv n (Fh Ξ α β hhat) (2 * Real.exp Ξ) = 0 := by
  let b := 2 * Real.exp Ξ
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (Fh Ξ α β hhat) (Set.Ioi 0) := contDiffOn_Fh hΞ h
  have hc : ContinuousOn (iteratedDeriv n (Fh Ξ α β hhat)) (Set.Ioi 0) := by
    refine (hd.continuousOn_iteratedDerivWithin (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)) isOpen_Ioi.uniqueDiffOn).congr ?_
    intro x hx
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm
  have hzero (x : ℝ) (hx : b < x) : iteratedDeriv n (Fh Ξ α β hhat) x = 0 := by
    have heq : Filter.EventuallyEq (nhds x) (Fh Ξ α β hhat) (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Fh_eq_zero_of_exp_le hΞ (show b < y from hy).le
    rw [heq.iteratedDeriv_eq n]
    simp
  have hm : b ∈ closure (Set.Ioi b) := by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  have hn : Filter.NeBot (nhdsWithin b (Set.Ioi b)) := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hl := ((hc b hb).mono (Set.Ioi_subset_Ioi hb.le)).tendsto
  have heq : Filter.EventuallyEq (nhdsWithin b (Set.Ioi b))
      (iteratedDeriv n (Fh Ξ α β hhat)) (fun _ => (0 : ℝ)) :=
    eventually_mem_nhdsWithin.mono fun x hx => hzero x hx
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' heq.symm)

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