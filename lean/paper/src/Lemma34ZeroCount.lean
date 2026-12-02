import Lemma34Hyp

/-!
# The zero-count estimate `#{γ : |γ| ≤ T} ≪ log N · T log T` (milestone (b))

From the per-unit-strip count (3.5) of `ZeroEnumeration` we deduce the global
counting estimate used in the paper's (3.9): covering the interval `[-T,T]` by
`O(T)` unit strips, the number of zeros with `|γ| ≤ T` is
`O(log(d(T+2)) · (T+2))`.  This is the `N(T)` form of the zero count.
-/

namespace BandCollapse

open Filter

/-- Number of enumerated zeros with `t ≤ γ n < t+1`. -/
noncomputable def unitStripCount (γ : ℤ → ℝ) (t : ℝ) : ℕ :=
  (Set.ncard {n : ℤ | t ≤ γ n ∧ γ n < t + 1})

/-- Number of enumerated zeros with `|γ n| ≤ T`. -/
noncomputable def zeroCountUpTo (γ : ℤ → ℝ) (T : ℝ) : ℕ :=
  (Set.ncard {n : ℤ | |γ n| ≤ T})

theorem zeroCountUpTo_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ T : ℝ, 0 ≤ T →
      (zeroCountUpTo Z.γ T : ℝ) ≤
        C' * (T + 2) * Real.log ((χ.conductor : ℝ) * (T + 2)) := by
  obtain ⟨C, hC0, hstrip⟩ := Z.strip_card_bound
  have hdpos : 0 < χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  have hd0 : 0 < (χ.conductor : ℝ) := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hdpos
  refine ⟨6 * C, by positivity, ?_⟩
  intro T hT
  choose s hsval hscard using hstrip
  set K : ℕ := Nat.floor T + 2 with hKdef
  have hKle : (K : ℝ) ≤ T + 2 := by
    have h1 : (Nat.floor T : ℝ) ≤ T := Nat.floor_le hT
    have h2 : (K : ℝ) = (Nat.floor T : ℝ) + 2 := by simp [hKdef]
    linarith
  have hKbig : T + 1 < (K : ℝ) := by
    have h1 : T < (Nat.floor T : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : (K : ℝ) = (Nat.floor T : ℝ) + 2 := by simp [hKdef]
    linarith
  -- cover `[-T,T]` by the strips `[j, j+1)` with `-K ≤ j ≤ K`
  have hcover : {n : ℤ | |Z.γ n| ≤ T} ⊆
      (↑((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion (fun j => s (j : ℝ))) : Set ℤ) := by
    intro n hn
    have hnT : |Z.γ n| ≤ T := hn
    have hjlow : (-(K : ℤ)) ≤ ⌊Z.γ n⌋ := by
      have hlow : -((K : ℝ)) < (⌊Z.γ n⌋ : ℝ) := by
        have h1 : (⌊Z.γ n⌋ : ℝ) > Z.γ n - 1 := by
          have := Int.lt_floor_add_one (Z.γ n)
          linarith
        have h2 : Z.γ n ≥ -T := by
          have := neg_abs_le (Z.γ n)
          linarith
        linarith
      exact_mod_cast hlow.le
    have hjhigh : ⌊Z.γ n⌋ ≤ (K : ℤ) := by
      have hup : (⌊Z.γ n⌋ : ℝ) < (K : ℝ) := by
        have h1 : (⌊Z.γ n⌋ : ℝ) ≤ Z.γ n := Int.floor_le _
        have h2 : Z.γ n ≤ T := by
          have := le_abs_self (Z.γ n)
          linarith
        linarith
      exact_mod_cast hup.le
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨⌊Z.γ n⌋, by rw [Finset.mem_Icc]; exact ⟨hjlow, hjhigh⟩, ?_⟩
    exact (hsval ((⌊Z.γ n⌋ : ℤ) : ℝ) n).mpr ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  -- cardinality of the finite union
  have hcard1 : (zeroCountUpTo Z.γ T : ℝ) ≤
      ((((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion (fun j => s (j : ℝ))).card : ℕ) : ℝ) := by
    have h := Set.ncard_le_ncard hcover
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  -- strip bound, summed over the `2K+1` strips
  have hsum_le : ((((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion
      (fun j => s (j : ℝ))).card : ℕ) : ℝ) ≤
      (((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℕ) : ℝ) *
        (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := by
    have h1 : ((((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion
        (fun j => s (j : ℝ))).card : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((s (j : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((s (j : ℝ)).card : ℝ) ≤
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hcardj := hscard (j : ℝ)
      have habs : |((j : ℝ))| ≤ (K : ℝ) := by
        rw [Finset.mem_Icc] at hj
        rw [abs_le]
        exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      have hlogj : Real.log ((χ.conductor : ℝ) * (|((j : ℝ))| + 2)) ≤
          Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2)) := by
        refine Real.log_le_log (by positivity) ?_
        nlinarith [hd0.le, habs]
      exact le_trans hcardj (mul_le_mul_of_nonneg_left hlogj hC0)
    have h3 : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) =
        (((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℕ) : ℝ) *
          (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith [h1, h2, h3]
  -- explicit cardinality of the index set
  have hcardIcc : (((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hz : (K : ℤ) + 1 - (-(K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hz, Int.toNat_natCast]
    push_cast
    ring
  -- the `log` factor is `O(log(d(T+2)))`
  have hlogK : Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2)) ≤
      2 * Real.log ((χ.conductor : ℝ) * (T + 2)) := by
    have hK2 : (K : ℝ) + 2 ≤ 2 * (T + 2) := by linarith
    have harg1 : 0 < (χ.conductor : ℝ) * ((K : ℝ) + 2) := by positivity
    have harg2 : 0 < (χ.conductor : ℝ) * (T + 2) := by positivity
    have step1 : Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2)) ≤
        Real.log ((χ.conductor : ℝ) * (2 * (T + 2))) := by
      refine Real.log_le_log harg1 ?_
      nlinarith [hd0.le]
    have harg3 : (χ.conductor : ℝ) * (2 * (T + 2)) =
        2 * ((χ.conductor : ℝ) * (T + 2)) := by ring
    have step2 : Real.log ((χ.conductor : ℝ) * (2 * (T + 2))) =
        Real.log 2 + Real.log ((χ.conductor : ℝ) * (T + 2)) := by
      rw [harg3, Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 ≤ Real.log ((χ.conductor : ℝ) * (T + 2)) := by
      refine Real.log_le_log (by norm_num) ?_
      nlinarith [hd1, hT]
    rw [step2] at step1
    linarith
  -- final arithmetic: `(2K+1) ≤ 3(T+2)` and `log K-term ≤ 2 log T-term`
  have hK2pos : (0 : ℝ) ≤ 2 * (K : ℝ) + 1 := by positivity
  have hK3 : 2 * (K : ℝ) + 1 ≤ 3 * (T + 2) := by nlinarith [hKle]
  have hlogpos : 0 ≤ Real.log ((χ.conductor : ℝ) * (T + 2)) := by
    refine Real.log_nonneg ?_
    nlinarith [hd1, hT]
  have hmain : (zeroCountUpTo Z.γ T : ℝ) ≤ (2 * (K : ℝ) + 1) *
      (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := by
    calc (zeroCountUpTo Z.γ T : ℝ)
        ≤ ((((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion
            (fun j => s (j : ℝ))).card : ℕ) : ℝ) := hcard1
      _ ≤ (((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℕ) : ℝ) *
            (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := hsum_le
      _ = (2 * (K : ℝ) + 1) *
            (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))) := by rw [hcardIcc]
  have hClog : C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2)) ≤
      2 * C * Real.log ((χ.conductor : ℝ) * (T + 2)) := by
    calc C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2))
        ≤ C * (2 * Real.log ((χ.conductor : ℝ) * (T + 2))) := by
          exact mul_le_mul_of_nonneg_left hlogK hC0
      _ = 2 * C * Real.log ((χ.conductor : ℝ) * (T + 2)) := by ring
  have hstep : (2 * (K : ℝ) + 1) * (C * Real.log ((χ.conductor : ℝ) * ((K : ℝ) + 2)))
      ≤ (2 * (K : ℝ) + 1) * (2 * C * Real.log ((χ.conductor : ℝ) * (T + 2))) := by
    exact mul_le_mul_of_nonneg_left hClog hK2pos
  have hfinal : (2 * (K : ℝ) + 1) * (2 * C * Real.log ((χ.conductor : ℝ) * (T + 2)))
      ≤ (6 * C) * (T + 2) * Real.log ((χ.conductor : ℝ) * (T + 2)) := by
    have h2C : 0 ≤ 2 * C * Real.log ((χ.conductor : ℝ) * (T + 2)) := by positivity
    nlinarith [hK3, h2C]
  linarith [hmain, hstep, hfinal]

end BandCollapse
