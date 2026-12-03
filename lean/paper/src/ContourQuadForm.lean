/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuadForm
import Orthogonality
import ContourSingleSlot

/-!
# The character-side assembly of the quadratic form

`QuadForm.lean` defines the arithmetic quadratic form with an abstract character
factor, and `charFactorNat` as the difference of the two congruence indicators.
`Orthogonality.lean` proves the odd-character orthogonality identity in the
language of `ZMod`.

What is missing — and what this file supplies — is the bridge between them:

* `charFactorNat_eq_charAverage`: the arithmetic factor is the odd-character
  average `(2/φ) ∑_{χ odd} χ(m) conj χ(n)`;
* `charSum_sq_eq_quadForm`: the finite double-sum algebra that expands
  `(2/φ) ∑_{χ odd} ‖∑_n c_n χ(n)‖²` into the quadratic form, using the bridge.

Together these two reduce the P-block quadratic form to the discrete sum produced
by `ContourSingleSlot.gchi_single_slot`.  Note that no `Γ × Γ` Fubini is needed:
the contour integral has already been collapsed to a discrete series, so the
"double contour" is a finite double sum.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open ArithmeticFunction

attribute [local instance] Classical.propDecidable

namespace BandCollapse

/-! ## Character values at units and non-units -/

/-- A Dirichlet character vanishes off the units. -/
lemma chi_eq_zero_of_not_isUnit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : ¬ IsUnit a) : χ a = 0 :=
  χ.map_nonunit ha

/-- The inverse of a character value at a unit is the value at the inverse. -/
lemma chi_inv_apply_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : (χ a)⁻¹ = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  simp

/-- The conjugate of a character value at a unit is the value at the inverse. -/
lemma chi_conj_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have hnorm : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    simp
  rw [← Complex.inv_eq_conj hnorm]
  exact chi_inv_apply_eq χ ha

/-- The odd-character indicator is the projector `(1 - χ(-1))/2`. -/
lemma odd_indicator_eq_projector {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) :
    (if χ.Odd then z else 0) = (1 - χ (-1)) / 2 * z := by
  by_cases h : χ.Odd
  · rw [ite_eq_left h, one_sub_apply_neg_one χ h]
    ring
  · rw [ite_eq_right h, one_sub_apply_neg_one_of_not_odd χ h]
    ring

/-! ## `charFactorNat` in terms of `ZMod` -/

/-- `charFactorNat` is the difference of the two `ZMod` indicators, provided the
second index is a unit.  (Without that hypothesis the arithmetic factor is `0`
while the indicator `[n = m]` need not vanish, so the hypothesis is needed.) -/
lemma charFactorNat_eq_ite {N : ℕ} [NeZero N] {m n : ℕ}
    (hn : IsUnit (n : ZMod N)) :
    charFactorNat N m n
      = (if (n : ZMod N) = (m : ZMod N) then (1 : ℂ) else 0)
        - (if (n : ZMod N) = -(m : ZMod N) then (1 : ℂ) else 0) := by
  have hcopn : Nat.Coprime n N := (ZMod.isUnit_iff_coprime n N).mp hn
  have hiff1 : ((n : ZMod N) = (m : ZMod N)) ↔ n ≡ m [MOD N] :=
    ZMod.natCast_eq_natCast_iff n m N
  have hiff2 : ((n : ZMod N) = -(m : ZMod N)) ↔ (m + n) % N = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      rw [Nat.add_comm]
      exact Nat.mod_eq_zero_of_dvd h
    · intro h
      rw [Nat.add_comm] at h
      exact Nat.dvd_of_mod_eq_zero h
  unfold charFactorNat
  by_cases hcop : Nat.Coprime (m * n) N
  · rw [ite_eq_left hcop]
    by_cases h1 : (n : ZMod N) = (m : ZMod N)
    · rw [ite_eq_left h1, ite_eq_left (hiff1.mp h1)]
      by_cases h2 : (n : ZMod N) = -(m : ZMod N)
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff2.mpr h))]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff1.mpr h))]
      by_cases h2 : (n : ZMod N) = -(m : ZMod N)
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff2.mpr h))]
  · -- `m` is not a unit, so neither `m` nor `-m` can equal the unit `n`
    have hcopm : ¬ Nat.Coprime m N := by
      intro h
      exact hcop ((Nat.Coprime.mul_right h.symm hcopn.symm)).symm
    rw [ite_eq_right hcop]
    have hmn : (n : ZMod N) ≠ (m : ZMod N) := by
      intro h
      exact hcopm ((ZMod.isUnit_iff_coprime m N).mp (h ▸ hn))
    have hneg : (n : ZMod N) ≠ -(m : ZMod N) := by
      intro h
      have hun : IsUnit (-(m : ZMod N)) := h ▸ hn
      exact hcopm ((ZMod.isUnit_iff_coprime m N).mp ((IsUnit.neg_iff (m : ZMod N)).mp hun))
    rw [ite_eq_right hmn, ite_eq_right hneg]
    ring

/-! ## The orthogonality bridge -/

/-- **The arithmetic character factor is the odd-character average.**
`charFactorNat N m n = (2/φ(N)) ∑_{χ odd} χ(m) conj χ(n)`.

This is `Orthogonality.odd_orthogonality` transported from `ZMod` to `ℕ`: the
odd-character projector `(1 - χ(-1))/2` turns the average into
`(1/φ) ∑_χ (1 - χ(-1)) χ(n⁻¹) χ(m)`, and `conj χ(n) = χ(n⁻¹)` at the unit `n`. -/
theorem charFactorNat_eq_charAverage {N : ℕ} [NeZero N] (m n : ℕ) :
    charFactorNat N m n
      = (2 / (N.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            (if χ.Odd then χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N)) else 0) := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast hpos.ne'
  by_cases hn : IsUnit (n : ZMod N)
  · rw [charFactorNat_eq_ite hn]
    have hS : (∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N)) else 0))
        = (1 / 2 : ℂ) * ∑ χ : DirichletCharacter ℂ N,
            (1 - χ (-1)) * (χ ((n : ZMod N)⁻¹) * χ (m : ZMod N)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [odd_indicator_eq_projector, chi_conj_eq_inv χ hn]
      ring
    rw [hS, ← odd_orthogonality (m : ZMod N) (n : ZMod N) hn]
    field_simp
  · -- `n` is not a unit: both sides vanish
    have hzero : charFactorNat N m n = 0 := by
      unfold charFactorNat
      by_cases hcop : Nat.Coprime (m * n) N
      · rw [ite_eq_left hcop]
        exact absurd ((hcop.symm.coprime_dvd_right (dvd_mul_left n m)).symm)
          (fun h => hn ((ZMod.isUnit_iff_coprime n N).mpr h))
      · rw [ite_eq_right hcop]
    rw [hzero]
    have hsum : (∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N)) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun χ _ => ?_)
      by_cases hodd : χ.Odd
      · rw [ite_eq_left hodd, chi_eq_zero_of_not_isUnit χ hn]
        simp
      · rw [ite_eq_right hodd]
    rw [hsum, mul_zero]

/-- The odd-character sum of `χ(m) conj χ(n)` is `(φ/2)` times the arithmetic factor. -/
lemma sum_odd_chi_mul_conj {N : ℕ} [NeZero N] (m n : ℕ) :
    (∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N)) else 0))
      = ((N.totient : ℂ) / 2) * charFactorNat N m n := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast hpos.ne'
  rw [charFactorNat_eq_charAverage]
  field_simp

/-- `‖z‖²` as a complex number is `z * conj z`. -/
lemma sq_norm_eq_mul_conj (z : ℂ) :
    ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
  rw [sq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- **The finite double-sum algebra.**  Expanding the squared modulus of the
truncated character sum and swapping the finite sums pulls out the character
average, which `charFactorNat_eq_charAverage` identifies with `charFactorNat`. -/
theorem charSum_sq_eq_doubleSum {N : ℕ} [NeZero N] (s : Finset ℕ) (a : ℕ → ℂ) :
    (2 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then ((‖∑ n ∈ s, a n * χ (n : ZMod N)‖ : ℝ) : ℂ) ^ 2 else 0)
      = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) * charFactorNat N m n := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast hpos.ne'
  -- expand each summand
  have hexp : ∀ χ : DirichletCharacter ℂ N,
      (if χ.Odd then ((‖∑ n ∈ s, a n * χ (n : ZMod N)‖ : ℝ) : ℂ) ^ 2 else 0)
        = ∑ m ∈ s, ∑ n ∈ s,
            (if χ.Odd then a m * (starRingEnd ℂ) (a n)
              * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0) := by
    intro χ
    by_cases hodd : χ.Odd
    · rw [ite_eq_left hodd]
      have hconj : (starRingEnd ℂ) (∑ n ∈ s, a n * χ (n : ZMod N))
          = ∑ n ∈ s, (starRingEnd ℂ) (a n) * (starRingEnd ℂ) (χ (n : ZMod N)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun n _ => map_mul _ _ _)
      rw [sq_norm_eq_mul_conj, hconj, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
      rw [ite_eq_left hodd]
      ring
    · rw [ite_eq_right hodd]
      symm
      refine Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero (fun n _ => ?_))
      rw [ite_eq_right hodd]
  -- swap `χ` to the inside
  have hswap : (∑ χ : DirichletCharacter ℂ N, ∑ m ∈ s, ∑ n ∈ s,
        (if χ.Odd then a m * (starRingEnd ℂ) (a n)
          * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0))
      = ∑ m ∈ s, ∑ n ∈ s, ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then a m * (starRingEnd ℂ) (a n)
            * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
  -- factor the `χ`-independent part and identify the average
  have hfac : ∀ m ∈ s, ∀ n ∈ s,
      (∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then a m * (starRingEnd ℂ) (a n)
            * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0))
        = a m * (starRingEnd ℂ) (a n) * (((N.totient : ℂ) / 2) * charFactorNat N m n) := by
    intro m _ n _
    rw [← sum_odd_chi_mul_conj (N := N) m n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hodd : χ.Odd
    · rw [ite_eq_left hodd, ite_eq_left hodd]
    · rw [ite_eq_right hodd, ite_eq_right hodd, mul_zero]
  calc (2 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then ((‖∑ n ∈ s, a n * χ (n : ZMod N)‖ : ℝ) : ℂ) ^ 2 else 0)
      = (2 / (N.totient : ℂ)) * (∑ χ : DirichletCharacter ℂ N, ∑ m ∈ s, ∑ n ∈ s,
          (if χ.Odd then a m * (starRingEnd ℂ) (a n)
            * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0)) := by
        rw [Finset.sum_congr rfl (fun χ _ => hexp χ)]
    _ = (2 / (N.totient : ℂ)) * (∑ m ∈ s, ∑ n ∈ s, ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then a m * (starRingEnd ℂ) (a n)
            * (χ (m : ZMod N) * (starRingEnd ℂ) (χ (n : ZMod N))) else 0)) := by
        rw [hswap]
    _ = (2 / (N.totient : ℂ)) * (∑ m ∈ s, ∑ n ∈ s,
          a m * (starRingEnd ℂ) (a n) * (((N.totient : ℂ) / 2) * charFactorNat N m n)) := by
        rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => hfac m hm n hn))]
    _ = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) * charFactorNat N m n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        field_simp

/-! ## From the character sum to `quadForm` -/

/-- The single-slot coefficient `Λ(n)/√n · H(n)`. -/
noncomputable def slotCoeff (H : ℕ → ℂ) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * H n

/-- The product of two single-slot coefficients is the `quadForm` weight. -/
lemma slotCoeff_mul_conj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (H : ℕ → ℂ) :
    slotCoeff H m * (starRingEnd ℂ) (slotCoeff H n)
      = lambdaWeight m n * H m * (starRingEnd ℂ) (H n) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hconj : (starRingEnd ℂ) (slotCoeff H n)
      = (vonMangoldt n : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (H n) := by
    simp [slotCoeff]
  rw [hconj]
  unfold slotCoeff lambdaWeight
  have hsqrt : ((Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ)
      = ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul hm0]
    push_cast
    ring
  rw [hsqrt]
  have hmne : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    exact_mod_cast this.ne'
  have hnne : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact_mod_cast this.ne'
  field_simp

set_option maxHeartbeats 1600000 in
/-- **The P-block quadratic form as a character sum.**  With the single-slot
coefficients of `ContourSingleSlot.gchi_single_slot`, the odd-character average
of the squared truncated sums is exactly the arithmetic quadratic form. -/
theorem charSum_sq_eq_quadForm {N M : ℕ} [NeZero N] (H : ℕ → ℂ) :
    (2 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then ((‖∑ n ∈ Finset.Icc 1 M, slotCoeff H n * χ (n : ZMod N)‖ : ℝ) : ℂ)
            ^ 2 else 0)
      = quadForm M H (charFactorNat N) := by
  rw [charSum_sq_eq_doubleSum]
  unfold quadForm
  refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
  simp only [Finset.mem_Icc] at hm hn
  rw [slotCoeff_mul_conj hm.1 hn.1]

/-- **The P-block from the single-slot values.**  If the contour functional of
every character is the truncated single-slot sum — which is what
`ContourSingleSlot.gchi_single_slot` provides once the band limit truncates the
series at `M` — then the P-block quadratic form is `quadForm M H (charFactorNat N)`.

This is the interface between the analytic side (`gchi_single_slot`, which
evaluates the contour integral) and the arithmetic side (`quadForm`, the object
that `QuadForm.quadForm_diagonal` collapses below `N/2`). -/
theorem P_block_eq_quadForm {N M : ℕ} [NeZero N] (H : ℕ → ℂ)
    (Λχ : DirichletCharacter ℂ N → ℂ)
    (hΛ : ∀ χ, Λχ χ = -∑ n ∈ Finset.Icc 1 M, slotCoeff H n * χ (n : ZMod N)) :
    (2 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then ((‖Λχ χ‖ : ℝ) : ℂ) ^ 2 else 0)
      = quadForm M H (charFactorNat N) := by
  rw [show (∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then ((‖Λχ χ‖ : ℝ) : ℂ) ^ 2 else 0))
      = ∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then ((‖∑ n ∈ Finset.Icc 1 M, slotCoeff H n * χ (n : ZMod N)‖ : ℝ) : ℂ)
          ^ 2 else 0) from by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [hΛ χ, norm_neg]]
  exact charSum_sq_eq_quadForm H

end BandCollapse
