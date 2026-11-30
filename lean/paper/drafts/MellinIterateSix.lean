import Mathlib
import IntervalIBP2

open MeasureTheory Set
open scoped Real BigOperators

/-!
# DRAFT (2026-11-30): the two analytic lemmas behind Li--Liu (7.1) and (7.9)

Status: every declaration below is fully proved, and `#print axioms` for all four is
`[propext, Classical.choice, Quot.sound]`.  Checked with
`lake env lean drafts/MellinIterateSix.lean` from `lean/paper/`.  This file lives outside
`src/` on purpose: it is not in `lakefile.toml` `roots`, so `lake build` and `audit_all.py`
do not see it yet.

To adopt: split at `norm_prod_complex` into `src/MellinIterateK.lean` (`mellin_iterate_ibp`)
and `src/MellinDecaySix.lean` (the rest, with `import MellinIterateK`), add both names to
`roots`, then `LAKE_JOBS=6 lake build` and `python3 audit_all.py`.

* `mellin_iterate_ibp` -- the k-fold Mellin integration by parts that PROGRESS.md rounds 46-47
  records as "induction failed 6 times".  The fix is to quantify over `Φ` *inside* the
  statement that is induction'd (`have main : ∀ k Φ, …`), so the induction hypothesis can be
  instantiated at `deriv Φ`.
* `norm_mellin_decay_six` -- **(7.1) of Lemma 7.1**: `‖PhiTilde(σ+it)‖ ≤ C (1+|t|)⁻⁶`,
  uniformly for `σ` in a compact interval.  The support hypothesis ranges over `n ≤ 6`
  (the sixth derivative is what the remaining transform integrates).

What this does NOT give: (7.9) on all vertical lines `Re w > 0`.  Through (7.8) it only reaches
`Re w = 2σ`; (7.12) needs `Re w ∈ [2σ, 3/2]`, which requires integration by parts on `H₀`
itself and a half-line Mellin IBP lemma (`mellin_deriv_eq` is tied to the window `[1/3, 2/3]`).
-/

namespace BandCollapse

/-- **`k`-fold integration by parts for the Mellin transform.**  `mellin Φ s = ((-1)^k / ∏_{j<k} (s+j)) · mellin (Φ^[k]) (s+k)`. -/
theorem mellin_iterate_ibp {k : ℕ} {Φ : ℝ → ℂ}
    (hder : ∀ n : ℕ, n < k → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => (deriv^[n]) Φ y) ((deriv^[n + 1]) Φ x) x)
    (hcont : ∀ n : ℕ, n < k → Continuous (fun y : ℝ => (deriv^[n + 1]) Φ y))
    (hsupp : ∀ n : ℕ, n < k → ∀ x : ℝ, (deriv^[n]) Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))
    {s : ℂ} (hs : ∀ j : ℕ, j < k → s + j ≠ 0) :
    mellin Φ s =
      ((-1 : ℂ) ^ k) / (∏ j ∈ Finset.range k, (s + j)) * mellin (fun y : ℝ => (deriv^[k]) Φ y) (s + k) := by
  have main : ∀ (k : ℕ) (Φ : ℝ → ℂ),
      (∀ n : ℕ, n < k → ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => (deriv^[n]) Φ y) ((deriv^[n + 1]) Φ x) x) →
      (∀ n : ℕ, n < k → Continuous (fun y : ℝ => (deriv^[n + 1]) Φ y)) →
      (∀ n : ℕ, n < k → ∀ x : ℝ, (deriv^[n]) Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)) →
      ∀ s : ℂ, (∀ j : ℕ, j < k → s + j ≠ 0) →
        mellin Φ s =
          ((-1 : ℂ) ^ k) / (∏ j ∈ Finset.range k, (s + j)) * mellin (fun y : ℝ => (deriv^[k]) Φ y) (s + k) := by
    intro k
    induction k with
    | zero =>
        intro Φ _ _ _ s _
        simp
    | succ k ih =>
        intro Φ hder hcont hsupp s hs
        have hk : 0 < k + 1 := Nat.zero_lt_succ k
        have hstep : mellin Φ s = -(1 / s) * mellin (deriv Φ) (s + 1) :=
          mellin_deriv_eq (by simpa using hs 0 hk) (hsupp 0 hk) (hder 0 hk) (hcont 0 hk)
        -- shifting the iterate:  (deriv^[n]) (deriv Φ) = deriv^[n+1] Φ
        have e1 : ∀ (n : ℕ) (y : ℝ), (deriv^[n]) (deriv Φ) y = (deriv^[n + 1]) Φ y := by
          intro n y
          rw [Function.iterate_succ, Function.comp_apply]
        have e1f : ∀ n : ℕ, (fun y : ℝ => (deriv^[n]) (deriv Φ) y) = (fun y : ℝ => (deriv^[n + 1]) Φ y) := by
          intro n
          funext y
          exact e1 n y
        have hder' : ∀ n : ℕ, n < k → ∀ x : ℝ,
            HasDerivAt (fun y : ℝ => (deriv^[n]) (deriv Φ) y) ((deriv^[n + 1]) (deriv Φ) x) x := by
          intro n hn x
          rw [e1f n, e1 (n + 1) x]
          exact hder (n + 1) (Nat.succ_lt_succ hn) x
        have hcont' : ∀ n : ℕ, n < k → Continuous (fun y : ℝ => (deriv^[n + 1]) (deriv Φ) y) := by
          intro n hn
          rw [e1f (n + 1)]
          exact hcont (n + 1) (Nat.succ_lt_succ hn)
        have hsupp' : ∀ n : ℕ, n < k → ∀ x : ℝ,
            (deriv^[n]) (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := by
          intro n hn x hx
          rw [e1 n x] at hx
          exact hsupp (n + 1) (Nat.succ_lt_succ hn) x hx
        have hs' : ∀ j : ℕ, j < k → s + 1 + j ≠ 0 := by
          intro j hj
          rw [show s + 1 + j = s + ((j + 1 : ℕ) : ℂ) by push_cast; ring]
          exact hs (j + 1) (Nat.succ_lt_succ hj)
        have hih := ih (deriv Φ) hder' hcont' hsupp' (s + 1) hs'
        rw [hstep, hih, e1f k]
        have hprod : ∏ j ∈ Finset.range (k + 1), (s + j)
            = (∏ j ∈ Finset.range k, (s + 1 + j)) * s := by
          rw [Finset.prod_range_succ']
          rw [show (s + ((0 : ℕ) : ℂ)) = s by simp]
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          push_cast
          ring
        have hpow : ((-1 : ℂ) ^ (k + 1)) = -((-1 : ℂ) ^ k) := by
          rw [pow_succ, mul_comm]; ring
        have hs0 : s ≠ 0 := by simpa using hs 0 hk
        have hB : (∏ j ∈ Finset.range k, (s + 1 + j)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro j hj
          exact hs' j (Finset.mem_range.mp hj)
        rw [hpow, hprod, show s + 1 + k = s + (k + 1) by ring]
        field_simp
        congr 2
        · push_cast
          ring
  exact main k Φ hder hcont hsupp s hs


/-- Norm of a finite product of complex numbers. -/
theorem norm_prod_complex (u : Finset ℕ) (f : ℕ → ℂ) :
    ‖∏ j ∈ u, f j‖ = ∏ j ∈ u, ‖f j‖ := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.norm_mul, ih]

/-- Pointwise monotonicity of a finite real product of nonnegative factors. -/
theorem prod_le_prod_real {u : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ j ∈ u, 0 ≤ f j)
    (h : ∀ j ∈ u, f j ≤ g j) :
    ∏ j ∈ u, f j ≤ ∏ j ∈ u, g j := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hf' : ∀ j ∈ u, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have h' : ∀ j ∈ u, f j ≤ g j := fun j hj => h j (Finset.mem_insert_of_mem hj)
      have h0 : (0 : ℝ) ≤ g i := (hf i (by simp)).trans (h i (by simp))
      exact mul_le_mul (h i (by simp)) (ih hf' h') (Finset.prod_nonneg hf') h0

/-- **(7.1) of Li--Liu, Lemma 7.1: `‖PhiTilde(σ+it)‖ ≤ C (1+|t|)⁻⁶`**, uniformly for `σ` in a compact
interval `[a, b] ⊂ (0, ∞)`, for a model function with bounded derivatives through order six. -/
theorem norm_mellin_decay_six {Φ : ℝ → ℂ} {M₆ a b : ℝ} (ha : 0 < a)
    (hder : ∀ n : ℕ, n < 6 → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => (deriv^[n]) Φ y) ((deriv^[n + 1]) Φ x) x)
    (hcont : ∀ n : ℕ, n < 6 → Continuous (fun y : ℝ => (deriv^[n + 1]) Φ y))
    (hsupp : ∀ n : ℕ, n ≤ 6 → ∀ x : ℝ, (deriv^[n]) Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))
    (hM : ∀ x : ℝ, ‖(deriv^[6]) Φ x‖ ≤ M₆) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6 := by
  have hM0 : (0 : ℝ) ≤ M₆ := le_trans (norm_nonneg _) (hM 0)
  have hB0 : (0 : ℝ) ≤ M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) :=
    mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
  have hApos : (0 : ℝ) < ∏ j ∈ Finset.range 6, (a + (j : ℝ)) := by
    refine Finset.prod_pos (fun j _ => ?_)
    have : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.zero_le j
    linarith
  refine ⟨2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
    max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1, ?_⟩
  intro σ hσ t
  obtain ⟨hσ1, hσ2⟩ := mem_Icc.mp hσ
  have hσ0 : (0 : ℝ) < σ := lt_of_lt_of_le ha hσ1
  set s : ℂ := ((σ : ℂ) + (t : ℂ) * Complex.I) with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have hsjre : ∀ j : ℕ, (s + (j : ℂ)).re = σ + (j : ℝ) := by
    intro j
    rw [Complex.add_re, hre]
    simp
  have hsjim : ∀ j : ℕ, (s + (j : ℂ)).im = t := by
    intro j
    rw [Complex.add_im]
    simp [hsdef]
  have hsjpos : ∀ j : ℕ, (0 : ℝ) < σ + (j : ℝ) := by
    intro j
    have : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.zero_le j
    linarith
  have hne : ∀ j : ℕ, j < 6 → s + (j : ℂ) ≠ 0 := by
    intro j _ h0
    have h := congrArg Complex.re h0
    rw [hsjre j] at h
    exact absurd h (ne_of_gt (hsjpos j))
  rw [mellin_iterate_ibp hder hcont (fun n hn => hsupp n (le_of_lt hn)) hne]
  -- the remaining Mellin transform is bounded, uniformly in `σ`
  have htail : ‖mellin (fun y : ℝ => (deriv^[6]) Φ y) (s + 6)‖ ≤ M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) := by
    have hle : ((2 / 3 : ℝ) ^ (σ + 5)) ≤ (2 / 3 : ℝ) ^ (a + 5) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h := norm_mellin_le (Ψ := fun y : ℝ => (deriv^[6]) Φ y) (M := M₆) hM
      (hsupp 6 (by norm_num)) (z := s + 6) (by
        rw [Complex.add_re, hre]
        simp
        linarith)
    rw [show (s + 6).re - 1 = σ + 5 by rw [Complex.add_re, hre]; simp; ring] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hM0)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num))
  -- the product of the shifts
  set P : ℝ := ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ with hP
  have hPpos : (0 : ℝ) < P := by
    refine Finset.prod_pos (fun j hj => ?_)
    exact norm_pos_iff.mpr (hne j (Finset.mem_range.mp hj))
  have hsq : ∀ j : ℕ, ‖s + (j : ℂ)‖ ^ 2 = (σ + (j : ℝ)) ^ 2 + t ^ 2 := by
    intro j
    rw [Complex.sq_norm, Complex.normSq_apply, hsjre j, hsjim j]
    ring
  have hf1 : ∀ j ∈ Finset.range 6, σ + (j : ℝ) ≤ ‖s + (j : ℂ)‖ := by
    intro j _
    have h2 : ((σ + (j : ℝ)) ^ 2) ≤ ‖s + (j : ℂ)‖ ^ 2 := by
      rw [hsq j]
      linarith [sq_nonneg t]
    have := sq_le_sq.mp h2
    simpa [abs_of_nonneg (hsjpos j).le, abs_of_nonneg (norm_nonneg _)] using this
  have hPA : (∏ j ∈ Finset.range 6, (a + (j : ℝ))) ≤ P := by
    rw [hP]
    exact prod_le_prod_real (fun j _ => by linarith [hσ1])
      (fun j hj => le_trans (by linarith [hσ1]) (hf1 j hj))
  have hf2 : ∀ j ∈ Finset.range 6, |t| ≤ ‖s + (j : ℂ)‖ := by
    intro j _
    have h2 : (|t| : ℝ) ^ 2 ≤ ‖s + (j : ℂ)‖ ^ 2 := by
      rw [hsq j]
      nlinarith [sq_nonneg (σ + (j : ℝ)), sq_abs t]
    have := sq_le_sq.mp h2
    simpa [abs_of_nonneg (norm_nonneg _)] using this
  have hPt : |t| ^ 6 ≤ P := by
    rw [hP]
    calc |t| ^ 6 = ∏ j ∈ Finset.range 6, |t| := by simp
      _ ≤ ∏ j ∈ Finset.range 6, ‖s + (j : ℂ)‖ := prod_le_prod_real (fun _ _ => abs_nonneg t) hf2
  -- combine
  have hcoef : ‖((-1 : ℂ) ^ 6 / ∏ j ∈ Finset.range 6, (s + (j : ℂ)))‖ = 1 / P := by
    rw [Complex.norm_div, norm_neg_pow, Complex.norm_pow, norm_prod_complex, hP,
      norm_one, one_pow, one_div]
  rw [norm_mul, hcoef]
  have hC0 : (0 : ℝ) ≤ 2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
      max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 :=
    mul_nonneg (mul_nonneg (by norm_num) hB0) (by positivity)
  have hmain : M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * (1 + |t|) ^ 6 ≤
      2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
        max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 * P := by
    by_cases h1 : |t| ≤ 1
    · -- small `t`: use `P ≥ ∏ (a + j)` and the factor `max ≥ (∏ (a + j))⁻¹`
      have hpow : (1 + |t|) ^ 6 ≤ (2 : ℝ) ^ 6 := by
        have h2 : (1 : ℝ) + |t| ≤ 2 := by linarith [abs_nonneg t]
        exact pow_le_pow_left₀ (by positivity) h2 6
      have hCP : (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
          max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) * P ≥
          (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
            max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) *
            (∏ j ∈ Finset.range 6, (a + (j : ℝ))) := mul_le_mul_of_nonneg_left hPA hC0
      have hCA : (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
          max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) *
          (∏ j ∈ Finset.range 6, (a + (j : ℝ))) ≥ (2 : ℝ) ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) := by
        have hm : (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ ≤ max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 :=
          le_max_left _ _
        calc (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
            max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) *
            (∏ j ∈ Finset.range 6, (a + (j : ℝ)))
            = (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3))) *
              (max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 *
                (∏ j ∈ Finset.range 6, (a + (j : ℝ)))) := by ring
          _ ≥ (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3))) *
              ((∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ *
                (∏ j ∈ Finset.range 6, (a + (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hApos.le) (by positivity)
          _ = (2 : ℝ) ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) := by
            rw [inv_mul_cancel₀ (ne_of_gt hApos)]
            ring
      have hstep1 : M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * (1 + |t|) ^ 6 ≤
          M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * (2 : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_left hpow hB0
      linarith
    · -- large `t`: use `P ≥ |t|⁶` and the factor `max ≥ 1`
      have h1t : (1 : ℝ) ≤ |t| := by linarith
      have hpow : (1 + |t|) ^ 6 ≤ ((2 : ℝ) * |t|) ^ 6 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [abs_nonneg t]
      have hCP : (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
          max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) * P ≥
          (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
            max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1) * |t| ^ 6 :=
        mul_le_mul_of_nonneg_left hPt hC0
      have hm : (1 : ℝ) ≤ max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 := le_max_right _ _
      have hC : (2 : ℝ) ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) ≤
          2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
            max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 := by
        have h : (1 : ℝ) * (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3))) ≤
            max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 *
              (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3))) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) hB0)
        nlinarith
      have hstep : M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * (1 + |t|) ^ 6 ≤
          M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * ((2 : ℝ) ^ 6 * |t| ^ 6) := by
        have h2 : ((2 : ℝ) * |t|) ^ 6 = (2 : ℝ) ^ 6 * |t| ^ 6 := by ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left hpow hB0
      have htnn : (0 : ℝ) ≤ |t| ^ 6 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hC htnn]
  have htp : (0 : ℝ) < (1 + |t|) ^ 6 := by positivity
  rw [le_div_iff₀ htp]
  calc (1 / P) * ‖mellin (fun y : ℝ => (deriv^[6]) Φ y) (s + 6)‖ * (1 + |t|) ^ 6
      ≤ (1 / P) * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) * (1 + |t|) ^ 6 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
    _ = M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3) * (1 + |t|) ^ 6 / P := by
        field_simp
    _ ≤ (2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
          max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 * P) / P :=
        (div_le_div_iff₀ hPpos hPpos).2 (mul_le_mul_of_nonneg_right hmain hPpos.le)
    _ = 2 ^ 6 * (M₆ * ((2 / 3 : ℝ) ^ (a + 5)) * (1 / 3)) *
          max (∏ j ∈ Finset.range 6, (a + (j : ℝ)))⁻¹ 1 := by field_simp

end BandCollapse
