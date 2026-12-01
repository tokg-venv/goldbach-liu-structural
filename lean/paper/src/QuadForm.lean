import Contour
import Collapse
import Identity

/-!
# The quadratic form of `T_N`

The paper's operator is described by its quadratic form

    <T_N v_g, v_f> = sum_{m,n} Lambda(m) Lambda(n) / sqrt(m n)
                       * H(m) * conj (H(n)) * (2/phi(N)) sum_chi chi(m) conj (chi(n))

with the character sum running over the odd characters mod `N`.  This file
defines the arithmetic side of that expression, and proves the general
sum-collapse lemma that the band limit invokes: if the weight dies off the
diagonal, the double sum is the diagonal sum. -/

open scoped BigOperators
open ArithmeticFunction

namespace BandCollapse

/-- The weight `Lambda(m) Lambda(n) / sqrt(m n)` of the quadratic form. -/
noncomputable def lambdaWeight (m n : ℕ) : ℂ :=
  (vonMangoldt m : ℂ) * (vonMangoldt n : ℂ) / (Real.sqrt ((m : ℝ) * n) : ℂ)

/-- **The quadratic form of `T_N`** on the contour: the arithmetic side, with
the character average left as an explicit factor `charFactor`. -/
noncomputable def quadForm (M : ℕ) (H : ℕ → ℂ) (charFactor : ℕ → ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
    lambdaWeight m n * H m * (starRingEnd ℂ) (H n) * charFactor m n

/-- **The collapse of the double sum.**  If the weight vanishes off the
diagonal then the quadratic form is the diagonal sum.  In the paper the
vanishing is supplied by `collapse_of_band_limit`: below `N/2` the two
congruence classes cannot be occupied off the diagonal. -/
theorem doubleSum_collapse {M : ℕ} (f : ℕ → ℕ → ℂ)
    (hoff : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 M, m ≠ n → f m n = 0) :
    (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, f m n)
      = ∑ m ∈ Finset.Icc 1 M, f m m := by
  refine Finset.sum_congr rfl ?_
  intro m hm
  refine Finset.sum_eq_single m ?_ ?_
  · intro n hn hne
    exact hoff m hm n hn (Ne.symm hne)
  · intro hnotmem
    exact absurd hm hnotmem

/-- The same collapse stated for the quadratic form: if the character factor
kills every off-diagonal term, the form is the diagonal sum. -/
theorem quadForm_collapse {M : ℕ} (H : ℕ → ℂ) (charFactor : ℕ → ℕ → ℂ)
    (hoff : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 M, m ≠ n →
      charFactor m n = 0) :
    quadForm M H charFactor
      = ∑ m ∈ Finset.Icc 1 M,
          lambdaWeight m m * H m * (starRingEnd ℂ) (H m) * charFactor m m := by
  unfold quadForm
  exact doubleSum_collapse
    (f := fun m n => lambdaWeight m n * H m * (starRingEnd ℂ) (H n) * charFactor m n)
    (by
      intro m hm n hn hne
      rw [hoff m hm n hn hne]
      ring)

/-! ## The collapse, concretely

The character average of the paper equals the difference of the two
congruence indicators.  Below `N/2` the off-diagonal part of that difference
vanishes (`not_admissible_of_ne`), so the quadratic form is a diagonal sum. -/

/-- The character average, in the form it takes after orthogonality: the
difference of the two congruence-class indicators. -/
noncomputable def charFactorNat (N : ℕ) (m n : ℕ) : ℂ :=
  if Nat.Coprime (m * n) N then
    (if n ≡ m [MOD N] then 1 else 0) - (if (m + n) % N = 0 then 1 else 0)
  else 0

/-- **The off-diagonal character factor vanishes below `N/2`.** -/
theorem charFactorNat_eq_zero {N m n : ℕ} (hN : 0 < N)
    (hm : 2 * m < N) (hn : 2 * n < N) (hne : m ≠ n) :
    charFactorNat N m n = 0 := by
  unfold charFactorNat
  have hnot := not_admissible_of_ne hN hm hn hne
  by_cases hcop : Nat.Coprime (m * n) N
  · rw [ite_eq_left hcop, ite_eq_right (fun h => hnot (Or.inl h)),
      ite_eq_right (fun h => hnot (Or.inr h))]
    ring
  · rw [ite_eq_right hcop]

/-- **The band-limited collapse of the quadratic form.**  If every index is
below `N/2`, only the diagonal survives. -/
theorem quadForm_collapse_bandlimit {N M : ℕ} (hN : 0 < N) (hM : 2 * M < N)
    (H : ℕ → ℂ) :
    quadForm M H (charFactorNat N)
      = ∑ m ∈ Finset.Icc 1 M,
          lambdaWeight m m * H m * (starRingEnd ℂ) (H m) * charFactorNat N m m := by
  refine quadForm_collapse H (charFactorNat N) ?_
  intro m hm n hn hne
  simp only [Finset.mem_Icc] at hm hn
  exact charFactorNat_eq_zero hN (by omega) (by omega) hne

/-! ## The diagonal sum in the paper's form

Below `N/2` the character factor is `1` on the diagonal, and the weight
`Lambda(m) Lambda(m) / sqrt(m m)` is `Lambda(m)^2 / m`.  What is left is
exactly the paper's `sum_m Lambda(m)^2 / m * |H(m)|^2`. -/

/-- **The character factor is `1` on the diagonal** below `N/2`. -/
theorem charFactorNat_self {N m : ℕ} (_hN : 0 < N) (hm : 1 ≤ m) (h2m : 2 * m < N)
    (hcop : Nat.Coprime m N) :
    charFactorNat N m m = 1 := by
  unfold charFactorNat
  have hcop' : Nat.Coprime (m * m) N := by
    have hh := hcop.pow_left 2
    rwa [pow_two] at hh
  rw [ite_eq_left hcop', ite_eq_left (Nat.ModEq.refl m)]
  have hne : (m + m) % N ≠ 0 := by
    intro h
    have hdvd : N ∣ m + m := Nat.dvd_of_mod_eq_zero h
    have hlt : m + m < N := by omega
    have hzero : m + m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  rw [ite_eq_right hne]
  ring

/-- **The diagonal weight is `Lambda(m)^2 / m`.** -/
theorem lambdaWeight_self {m : ℕ} (_hm : 1 ≤ m) :
    lambdaWeight m m = (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) := by
  unfold lambdaWeight
  have hsqrt : Real.sqrt ((m : ℝ) * m) = (m : ℝ) := by
    rw [show (m : ℝ) * m = (m : ℝ) ^ 2 by ring,
      Real.sqrt_sq (Nat.cast_nonneg m)]
  rw [hsqrt]
  push_cast
  ring

/-- **The band-limited quadratic form is the paper's diagonal sum.**  Below
`N/2`, `quadForm` equals `sum_m Lambda(m)^2 / m * H(m) * conj (H(m))`. -/
theorem quadForm_diagonal {N M : ℕ} (hN : 0 < N) (hM : 2 * M < N) (H : ℕ → ℂ) :
    quadForm M H (charFactorNat N)
      = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
          (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * H m * (starRingEnd ℂ) (H m) := by
  rw [quadForm_collapse_bandlimit hN hM, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [Finset.mem_Icc] at hm
  by_cases hcop : Nat.Coprime m N
  · rw [ite_eq_left hcop, charFactorNat_self hN hm.1 (by omega) hcop,
      lambdaWeight_self hm.1, mul_one]
  · rw [ite_eq_right hcop]
    unfold charFactorNat
    have hcop' : ¬ Nat.Coprime (m * m) N := by
      intro hc
      exact hcop (hc.coprime_dvd_left (dvd_mul_right m m))
    rw [ite_eq_right hcop']
    ring

end BandCollapse
