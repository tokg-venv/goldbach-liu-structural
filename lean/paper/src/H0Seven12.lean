import H0Weight

namespace BandCollapse

open MeasureTheory

/-!
# Inputs for (7.12): the integer values (7.11) and the constants `c_φ`, `a₀`

Li–Liu's Lemma 7.2 uses the integer values of `H0` at positive integers, (7.11):
`C0(k) = 0` for `k ≥ 1`, `J0(k) = 0` for `k ≥ 2`, and `H0(1) = -c_φ`, where
`c_φ = ∫_0^1 φ(u)^2 du`.  The real-valued versions are in `Beta5.lean`; the complex-valued
statements needed by the Mellin/contour arguments of (7.8)–(7.12) are collected here.

The symmetry `φ(u) = φ(1-u)` is the paper's assumption on the weight; it enters only in the
value `J0(1) = c_φ`. -/

/-- The complex analogue of the paper's constant `c_φ = ∫_0^1 φ(u)² du`. -/
noncomputable def cphiC (φ : ℝ → ℂ) : ℂ := ∫ u in Set.Ioc (0 : ℝ) 1, (φ u) ^ 2

/-- The complex analogue of `a₀ = ∫_0^∞ φ`. -/
noncomputable def a0C (φ : ℝ → ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), φ u

/-- (7.11): `C0(k) = 0` for every real `k ≥ 1`. -/
theorem C0C_eq_zero_of_one_le {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {k : ℝ} (hk : 1 ≤ k) :
    C0C φ k = 0 :=
  C0C_eq_zero_of_one_third_lt hsupp (by linarith)

/-- (7.11): `J0(k) = 0` for every real `k ≥ 2`. -/
theorem J0C_eq_zero_of_two_le {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {k : ℝ} (hk : 2 ≤ k) :
    J0C φ k = 0 :=
  J0C_eq_zero_of_four_thirds_lt hsupp (by linarith)

/-- (7.4)/(7.11): under the symmetry `φ(u) = φ(1-u)`, `J0(1) = c_φ`. -/
theorem J0C_one_eq_cphiC {φ : ℝ → ℂ} (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) :
    J0C φ 1 = cphiC φ := by
  unfold J0C cphiC
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
  rw [hφsym u]
  ring

/-- (7.11): `H0(1) = -c_φ`. -/
theorem H0C_one_eq_neg_cphiC {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) :
    H0C φ 1 = -cphiC φ := by
  unfold H0C
  rw [C0C_eq_zero_of_one_third_lt hsupp (by norm_num : (1 / 3 : ℝ) < 1), J0C_one_eq_cphiC hφsym]
  ring

/-- (7.11), packaged: for every positive integer `k`, `H0(k) = -c_φ` when `k = 1` and
`H0(k) = 0` otherwise. -/
theorem H0C_natCast_eq {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (k : ℕ) (hk : 1 ≤ k) :
    H0C φ (k : ℝ) = if k = 1 then -cphiC φ else 0 := by
  by_cases h1 : k = 1
  · subst h1
    simp [H0C_one_eq_neg_cphiC hsupp hφsym]
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ k)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [if_neg h1]
    unfold H0C
    rw [C0C_eq_zero_of_one_third_lt hsupp (by linarith),
      J0C_eq_zero_of_four_thirds_lt hsupp (by linarith)]
    ring

end BandCollapse
