import IntervalIBP2

/-!
# Iterated integration by parts for the Mellin transform

`IntervalIBP2.mellin_deriv_eq` is one integration by parts.  `mellin_iterate_ibp` iterates it
`k` times, and `mellin_deriv_two` (which `MellinDecayTwo` uses) is the case `k = 2`.

The induction has to be run on a statement that quantifies over the function *inside* the
statement (`have main : ∀ k Φ, …`), so that the induction hypothesis can be instantiated at
`deriv Φ`.  An induction at a fixed `Φ` cannot do that; that is what blocked this lemma in
rounds 46-47 of `docs/PROGRESS.md`. -/

namespace BandCollapse

open MeasureTheory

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

/-- **Two integrations by parts for the Mellin transform.**

  mellin Φ s = (s (s+1))⁻¹ · mellin Φ'' (s+2),

the case `k = 2` of `mellin_iterate_ibp`.  Needed for the four-fold exchange in (7.8):
after integrating one Mellin factor out, the remaining one must decay faster than `1/|t|`. -/
theorem mellin_deriv_two {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    mellin Φ s = (1 / (s * (s + 1))) * mellin (deriv (deriv Φ)) (s + 2) := by
  have h := mellin_iterate_ibp (k := 2) (Φ := Φ) (s := s)
    (fun n _ x => by
      interval_cases n
      · exact hdiff x
      · exact hdiff' x)
    (fun n _ => by
      interval_cases n
      · exact hcd
      · exact hcd')
    (fun n _ x hx => by
      interval_cases n
      · exact hsupp x hx
      · exact hsupp' x hx)
    (fun j _ => by
      interval_cases j
      · simpa using hs
      · simpa using hs1)
  have hprod : ∏ j ∈ Finset.range 2, (s + j) = s * (s + 1) := by
    simp [Finset.prod_range_succ]
  have hfun : (fun y : ℝ => (deriv^[2]) Φ y) = deriv (deriv Φ) := by
    funext y
    rfl
  rw [hprod, hfun] at h
  rw [h]
  congr 2 <;> push_cast <;> ring

end BandCollapse
