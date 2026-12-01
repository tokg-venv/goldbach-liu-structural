import Mathlib

/-!
# Iterated integration by parts and vertical polynomial decay for the Mellin transform

Candidate PR for `Mathlib/Analysis/MellinTransform.lean`.

## Main results

* `mellin_eq_interval_of_support_subset`: if `0 ≤ a ≤ b` and `f` is supported in `(a, b)`,
  then `mellin f s = ∫ t in a..b, (t : ℂ) ^ (s - 1) * f t`.
* `mellin_eq_neg_div_mul_mellin_deriv`: one-step integration by parts for `C¹` functions supported
  in `(a, b) ⊂ (0, ∞)` and `s ≠ 0`:
  `mellin f s = -(1 / s) * mellin (deriv f) (s + 1)`.
* `mellin_eq_mul_mellin_iteratedDeriv`: `k`-fold integration by parts for `C^k` functions supported
  in `(a, b) ⊂ (0, ∞)` and `s ∉ {0, -1, ..., -(k - 1)}`:
  `mellin f s = ((-1) ^ k / ∏ j ∈ Finset.range k, (s + j)) * mellin (iteratedDeriv k f) (s + k)`.
* `norm_mellin_le_of_iteratedDeriv_bound`: uniform polynomial vertical decay
  `‖mellin f (σ + t * I)‖ ≤ C / (1 + |t|) ^ k` for `σ ∈ [σ₁, σ₂] ⊂ (0, ∞)` and arbitrary `k : ℕ`.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace MellinIBP

private lemma eq_zero_of_not_mem_Ioo {f : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b) {x : ℝ} (hx : x ∉ Set.Ioo a b) : f x = 0 := by
  by_contra hne
  exact hx (hsupp x hne)

private lemma deriv_eq_zero_of_not_mem_Icc {f : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    deriv f x = 0 := by
  have hcases : x < a ∨ b < x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  rcases hcases with h | h
  · have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      exact eq_zero_of_not_mem_Ioo hsupp (fun hm => by linarith [hm.1, Set.mem_Iio.mp hy])
    rw [hev.deriv_eq]
    simp
  · have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      exact eq_zero_of_not_mem_Ioo hsupp (fun hm => by linarith [hm.2, Set.mem_Ioi.mp hy])
    rw [hev.deriv_eq]
    simp

private lemma integral_Ioi_eq_interval_ae {F : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hae : F =ᵐ[volume] (Set.Ioc a b).indicator F) :
    ∫ x in Set.Ioi (0 : ℝ), F x = ∫ x in a..b, F x := by
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b := by
    ext y
    exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt ha h.1, h⟩⟩
  rw [setIntegral_congr_ae measurableSet_Ioi (hae.mono fun _ hx _ => hx),
    ← integral_indicator measurableSet_Ioi, Set.indicator_indicator, hset,
    integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]

/-- **Mellin transform of a function supported in `(a, b) ⊂ [0, ∞)` reduces to an interval integral.** -/
theorem mellin_eq_interval_of_support_subset {f : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b) (s : ℂ) :
    mellin f s = ∫ t in a..b, (t : ℂ) ^ (s - 1) * f t := by
  have hae : (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t)
      =ᵐ[volume] (Set.Ioc a b).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) := by
    refine Eventually.of_forall (fun x => ?_)
    by_cases hmem : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hxnot : x ∉ Set.Ioo a b := fun ⟨h1, h2⟩ => hmem ⟨h1, h2.le⟩
      show (x : ℂ) ^ (s - 1) * f x = 0
      rw [eq_zero_of_not_mem_Ioo hsupp hxnot, mul_zero]
  unfold mellin
  simp only [smul_eq_mul]
  exact integral_Ioi_eq_interval_ae ha hab hae

private lemma mellin_deriv_eq_interval {f : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b) (s : ℂ) :
    mellin (deriv f) (s + 1) = ∫ t in a..b, (t : ℂ) ^ s * deriv f t := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
    rw [ae_iff]; simp
  have hae : (fun t : ℝ => (t : ℂ) ^ s * deriv f t)
      =ᵐ[volume] (Set.Ioc a b).indicator (fun t : ℝ => (t : ℂ) ^ s * deriv f t) := by
    refine hne.mono (fun x hx => ?_)
    by_cases hmem : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hxnot : x ∉ Set.Icc a b := fun ⟨h1, h2⟩ => hmem ⟨lt_of_le_of_ne h1 (Ne.symm hx), h2⟩
      show (x : ℂ) ^ s * deriv f x = 0
      rw [deriv_eq_zero_of_not_mem_Icc hsupp hxnot, mul_zero]
  unfold mellin
  have hsub : s + 1 - 1 = s := by ring
  simp only [smul_eq_mul, hsub]
  exact integral_Ioi_eq_interval_ae ha hab hae

/-- **One-step integration by parts for the Mellin transform:**
for a `C¹` function `f` supported in `(a, b) ⊂ (0, ∞)` and `s ≠ 0`,
`mellin f s = -(1 / s) * mellin (deriv f) (s + 1)`. -/
theorem mellin_eq_neg_div_mul_mellin_deriv {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hs : s ≠ 0)
    (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b)
    (hdiff : ∀ x : ℝ, HasDerivAt f (deriv f x) x)
    (hcd : Continuous (deriv f)) :
    mellin f s = -(1 / s) * mellin (deriv f) (s + 1) := by
  have hfa : f a = 0 := eq_zero_of_not_mem_Ioo hsupp (fun h => lt_irrefl a h.1)
  have hfb : f b = 0 := eq_zero_of_not_mem_Ioo hsupp (fun h => lt_irrefl b h.2)
  have hcont_pow : ∀ w : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ w) (Set.uIcc a b) := by
    intro w x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (Complex.continuousAt_ofReal_cpow_const x w
      (Or.inr (ne_of_gt (lt_of_lt_of_le ha hx.1)))).continuousWithinAt
  have hderiv_pow : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
    have hre : 0 < ((x : ℂ)).re := by exact_mod_cast hxpos
    have hd := ((hasDerivAt_id (x : ℂ)).cpow_const (c := s) (Or.inl hre)).comp_ofReal
    simpa [mul_one] using hd
  have hcontf : ContinuousOn f (Set.uIcc a b) := fun x _ => (hdiff x).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (s - 1)) volume a b :=
    ((hcont_pow (s - 1)).const_mul s).intervalIntegrable
  have hint2 : IntervalIntegrable (deriv f) volume a b := hcd.continuousOn.intervalIntegrable
  have hA : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (s - 1) * f t) volume a b :=
    (((hcont_pow (s - 1)).const_mul s).mul hcontf).intervalIntegrable
  have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s * deriv f t) volume a b :=
    ((hcont_pow s).mul hcd.continuousOn).intervalIntegrable
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hderiv_pow (fun x _ => hdiff x) hint1 hint2
  simp only [hfa, hfb, mul_zero, sub_zero] at hibp
  rw [intervalIntegral.integral_add hA hB] at hibp
  have hneg : ∫ t in a..b, s * (t : ℂ) ^ (s - 1) * f t =
      -∫ t in a..b, (t : ℂ) ^ s * deriv f t := eq_neg_of_add_eq_zero_left hibp
  have hpull : s * ∫ t in a..b, (t : ℂ) ^ (s - 1) * f t =
      -∫ t in a..b, (t : ℂ) ^ s * deriv f t := by
    rw [← intervalIntegral.integral_const_mul]
    simpa [mul_assoc] using hneg
  rw [mellin_eq_interval_of_support_subset ha.le hab hsupp s,
    mellin_deriv_eq_interval ha.le hab hsupp s]
  calc ∫ t in a..b, (t : ℂ) ^ (s - 1) * f t
      = (1 / s) * (s * ∫ t in a..b, (t : ℂ) ^ (s - 1) * f t) := by field_simp [hs]
    _ = (1 / s) * (-∫ t in a..b, (t : ℂ) ^ s * deriv f t) := by rw [hpull]
    _ = -(1 / s) * ∫ t in a..b, (t : ℂ) ^ s * deriv f t := by ring

/-- **`k`-fold integration by parts for the Mellin transform:**
for a `C^k` function `f` whose derivatives up to order `k - 1` are supported in `(a, b) ⊂ (0, ∞)`
and `s + j ≠ 0` for all `j < k`,
`mellin f s = ((-1) ^ k / ∏ j ∈ Finset.range k, (s + j)) * mellin (iteratedDeriv k f) (s + k)`. -/
theorem mellin_eq_mul_mellin_iteratedDeriv {k : ℕ} {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hder : ∀ n : ℕ, n < k → ∀ x : ℝ,
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x)
    (hcont : ∀ n : ℕ, n < k → Continuous (iteratedDeriv (n + 1) f))
    (hsupp : ∀ n : ℕ, n < k → ∀ x : ℝ, iteratedDeriv n f x ≠ 0 → x ∈ Set.Ioo a b)
    {s : ℂ} (hs : ∀ j : ℕ, j < k → s + j ≠ 0) :
    mellin f s =
      ((-1 : ℂ) ^ k) / (∏ j ∈ Finset.range k, (s + j)) * mellin (iteratedDeriv k f) (s + k) := by
  have main : ∀ (k : ℕ) (f : ℝ → ℂ),
      (∀ n : ℕ, n < k → ∀ x : ℝ,
        HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x) →
      (∀ n : ℕ, n < k → Continuous (iteratedDeriv (n + 1) f)) →
      (∀ n : ℕ, n < k → ∀ x : ℝ, iteratedDeriv n f x ≠ 0 → x ∈ Set.Ioo a b) →
      ∀ s : ℂ, (∀ j : ℕ, j < k → s + j ≠ 0) →
        mellin f s =
          ((-1 : ℂ) ^ k) / (∏ j ∈ Finset.range k, (s + j)) *
            mellin (iteratedDeriv k f) (s + k) := by
    intro k
    induction k with
    | zero =>
      intro f _ _ _ s _
      simp
    | succ k ih =>
      intro f hder hcont hsupp s hs
      have hk : 0 < k + 1 := Nat.zero_lt_succ k
      have h0der : ∀ x : ℝ, HasDerivAt f (deriv f x) x := by
        intro x
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hder 0 hk x
      have h0cont : Continuous (deriv f) := by
        simpa [iteratedDeriv_one] using hcont 0 hk
      have h0supp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b := by
        intro x hx
        exact hsupp 0 hk x (by simpa [iteratedDeriv_zero] using hx)
      have hstep : mellin f s = -(1 / s) * mellin (deriv f) (s + 1) :=
        mellin_eq_neg_div_mul_mellin_deriv ha hab (by simpa using hs 0 hk) h0supp h0der h0cont
      have hshift : ∀ n : ℕ, iteratedDeriv n (deriv f) = iteratedDeriv (n + 1) f := by
        intro n
        ext x
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
      have hder' : ∀ n : ℕ, n < k → ∀ x : ℝ,
          HasDerivAt (iteratedDeriv n (deriv f)) (iteratedDeriv (n + 1) (deriv f) x) x := by
        intro n hn x
        rw [hshift n, hshift (n + 1)]
        exact hder (n + 1) (Nat.succ_lt_succ hn) x
      have hcont' : ∀ n : ℕ, n < k → Continuous (iteratedDeriv (n + 1) (deriv f)) := by
        intro n hn
        rw [hshift (n + 1)]
        exact hcont (n + 1) (Nat.succ_lt_succ hn)
      have hsupp' : ∀ n : ℕ, n < k → ∀ x : ℝ,
          iteratedDeriv n (deriv f) x ≠ 0 → x ∈ Set.Ioo a b := by
        intro n hn x hx
        rw [hshift n] at hx
        exact hsupp (n + 1) (Nat.succ_lt_succ hn) x hx
      have hs' : ∀ j : ℕ, j < k → s + 1 + j ≠ 0 := by
        intro j hj
        rw [show s + 1 + j = s + ((j + 1 : ℕ) : ℂ) by push_cast; ring]
        exact hs (j + 1) (Nat.succ_lt_succ hj)
      have hih := ih (deriv f) hder' hcont' hsupp' (s + 1) hs'
      rw [hstep, hih, hshift k]
      have hprod : ∏ j ∈ Finset.range (k + 1), (s + j)
          = (∏ j ∈ Finset.range k, (s + 1 + j)) * s := by
        rw [Finset.prod_range_succ', show s + ((0 : ℕ) : ℂ) = s by simp]
        congr 1
        refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
      have hpow : ((-1 : ℂ) ^ (k + 1)) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
      have hs0 : s ≠ 0 := by simpa using hs 0 hk
      have hB : (∏ j ∈ Finset.range k, (s + 1 + j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => hs' j (Finset.mem_range.mp hj))
      rw [hpow, hprod, show s + 1 + (k : ℂ) = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hs0, hB]
  exact main k f hder hcont hsupp s hs

private lemma finset_prod_le_prod_nonneg {u : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ j ∈ u, 0 ≤ f j) (h : ∀ j ∈ u, f j ≤ g j) :
    ∏ j ∈ u, f j ≤ ∏ j ∈ u, g j := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => h j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (le_trans (hf i (Finset.mem_insert_self i s)) (h i (Finset.mem_insert_self i s)))

/-- **Uniform polynomial vertical decay of order `k` for the Mellin transform:**
for a `C^k` function `f` supported in `(a, b) ⊂ (0, ∞)` with `‖iteratedDeriv k f x‖ ≤ M`,
there exists `C ≥ 0` such that `‖mellin f (σ + t * I)‖ ≤ C / (1 + |t|) ^ k` for all
`σ ∈ [σ₁, σ₂] ⊂ (0, ∞)` and all `t : ℝ`. -/
theorem norm_mellin_le_of_iteratedDeriv_bound {k : ℕ} {f : ℝ → ℂ} {a b σ₁ σ₂ M : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hder : ∀ n : ℕ, n < k → ∀ x : ℝ,
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x)
    (hcont : ∀ n : ℕ, n < k → Continuous (iteratedDeriv (n + 1) f))
    (hsupp : ∀ n : ℕ, n ≤ k → ∀ x : ℝ, iteratedDeriv n f x ≠ 0 → x ∈ Set.Ioo a b)
    (hM : ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖mellin f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ k := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  let R : ℝ := max 1 (max (a ^ (σ₁ - 1)) (b ^ (σ₂ + (k : ℝ))))
  have hRnn : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  let B : ℝ := M * R * (b - a)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hM0 hRnn) (by linarith)
  have hApos : 0 < ∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)) := by
    refine Finset.prod_pos (fun j _ => ?_)
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  let C : ℝ := 2 ^ k * B * max (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹ 1
  have hC0 : 0 ≤ C := by
    have : (0 : ℝ) ≤ max (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹ 1 :=
      le_trans zero_le_one (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (by positivity) hB0) this
  refine ⟨C, hC0, fun σ hσm t => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₁ hσm.1
  have hne : ∀ j : ℕ, j < k → s + j ≠ 0 := by
    intro j _ h0
    have hre := congrArg Complex.re h0
    simp [hs_re] at hre
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hibp := mellin_eq_mul_mellin_iteratedDeriv ha hab hder hcont
    (fun n hn => hsupp n hn.le) hne
  -- Bound the Mellin transform of `iteratedDeriv k f` at `s + k` by `B`.
  have hmk : ‖mellin (iteratedDeriv k f) (s + k)‖ ≤ B := by
    rw [mellin_eq_interval_of_support_subset ha.le hab (hsupp k (le_refl k)) (s + k)]
    have hpt : ∀ x ∈ Set.uIoc a b, ‖(x : ℂ) ^ (s + (k : ℂ) - 1) * iteratedDeriv k f x‖ ≤ M * R := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hxpos : 0 < x := lt_trans ha hx.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have he : (s + (k : ℂ) - 1).re = σ + (k : ℝ) - 1 := by simp [hs_re]
      rw [he]
      have hxpow : x ^ (σ + (k : ℝ) - 1) ≤ R := by
        by_cases hx1 : x ≤ 1
        · have h1 : x ^ (σ + (k : ℝ) - 1) ≤ x ^ (σ₁ - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (by
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith [hσm.1])
          by_cases hsign : 0 ≤ σ₁ - 1
          · have h2 : x ^ (σ₁ - 1) ≤ 1 := Real.rpow_le_one hxpos.le hx1 hsign
            exact le_trans h1 (le_trans h2 (le_max_left _ _))
          · have h2 : x ^ (σ₁ - 1) ≤ a ^ (σ₁ - 1) :=
              Real.rpow_le_rpow_of_nonpos ha hx.1.le (le_of_not_ge hsign)
            exact le_trans h1 (le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _)))
        · have hx1' : 1 ≤ x := le_of_not_ge hx1
          have h1 : x ^ (σ + (k : ℝ) - 1) ≤ x ^ (σ₂ + (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx1' (by linarith [hσm.2])
          have h2 : x ^ (σ₂ + (k : ℝ)) ≤ b ^ (σ₂ + (k : ℝ)) :=
            Real.rpow_le_rpow hxpos.le hx.2 (by
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith [hσ₁, hσ])
          exact le_trans h1 (le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _)))
      calc x ^ (σ + (k : ℝ) - 1) * ‖iteratedDeriv k f x‖
          ≤ R * M := mul_le_mul hxpow (hM x) (norm_nonneg _) hRnn
        _ = M * R := mul_comm _ _
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hint_le
  -- Combine `hibp`, `hmk`, and the lower bound on `‖∏_{j<k} (s + j)‖`.
  have hnorm_ibp : ‖mellin f s‖ ≤ B / ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ := by
    rw [hibp, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_prod]
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hmk (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  by_cases ht1 : |t| ≤ 1
  · have hprod_ge : ∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)) ≤
        ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ := by
      refine finset_prod_le_prod_nonneg (fun j _ => by
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith) (fun j _ => ?_)
      calc σ₁ + (j : ℝ) ≤ (s + (j : ℂ)).re := by simp [hs_re, hσm.1]
        _ ≤ ‖s + (j : ℂ)‖ := Complex.re_le_norm _
    have hden_pos : 0 < ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ := lt_of_lt_of_le hApos hprod_ge
    have h1 : ‖mellin f s‖ ≤ B * (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹ := by
      calc ‖mellin f s‖ ≤ B / ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ := hnorm_ibp
        _ ≤ B / ∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)) :=
            div_le_div_of_nonneg_left hB0 hApos hprod_ge
        _ = B * (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹ := div_eq_mul_inv _ _
    have hpow : (1 + |t|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ k)]
    calc ‖mellin f s‖ * (1 + |t|) ^ k
        ≤ (B * (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹) * 2 ^ k :=
          mul_le_mul h1 hpow (by positivity) (mul_nonneg hB0 (inv_nonneg.mpr hApos.le))
      _ = 2 ^ k * B * (∏ j ∈ Finset.range k, (σ₁ + (j : ℝ)))⁻¹ := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by positivity) hB0)
  · have ht_gt : 1 < |t| := lt_of_not_ge ht1
    have ht_pos : 0 < |t| := lt_trans zero_lt_one ht_gt
    have hprod_ge : |t| ^ k ≤ ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ := by
      rw [show |t| ^ k = ∏ _j ∈ Finset.range k, |t| by simp]
      refine finset_prod_le_prod_nonneg (fun _ _ => abs_nonneg t) (fun j _ => ?_)
      have him : (s + (j : ℂ)).im = t := by simp [hs_im]
      rw [← him]
      exact Complex.abs_im_le_norm _
    have h1 : ‖mellin f s‖ ≤ B / |t| ^ k :=
      le_trans hnorm_ibp (div_le_div_of_nonneg_left hB0 (pow_pos ht_pos k) hprod_ge)
    have hpow : (1 + |t|) ^ k ≤ 2 ^ k * |t| ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ k)]
    calc ‖mellin f s‖ * (1 + |t|) ^ k
        ≤ (B / |t| ^ k) * (2 ^ k * |t| ^ k) :=
          mul_le_mul h1 hpow (by positivity) (div_nonneg hB0 (pow_nonneg ht_pos.le k))
      _ = 2 ^ k * B * 1 := by
          have hne' : |t| ^ k ≠ 0 := (pow_pos ht_pos k).ne'
          field_simp [hne']
      _ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (by positivity) hB0)

end MellinIBP
