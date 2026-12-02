import Mathlib
import Lemma34Hyp

/-!
# Local zero counting from the unit-strip bound (3.5)

From `ZeroEnumeration.strip_card_bound` we get a count for zeros in *any* interval:

  #{n in S : A <= gamma_n <= B} <= 2C (B - A + 2) log(d (max |A| |B| + 2)).

This is the local form needed by the dyadic shell estimates in the proof of (3.9).
-/

namespace BandCollapse

open scoped BigOperators

theorem zeroCount_interval_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℝ, A ≤ B → ∀ S : Finset ℤ,
      (∀ n ∈ S, A ≤ Z.γ n ∧ Z.γ n ≤ B) →
      (S.card : ℝ) ≤ C * (B - A + 2) *
        Real.log ((χ.conductor : ℝ) * (max |A| |B| + 2)) := by
  obtain ⟨C, hC0, hstrip⟩ := Z.strip_card_bound
  have hd1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne χ.conductor)
  refine ⟨2 * C, by positivity, ?_⟩
  intro A B hAB S hS
  choose s hs hcard using hstrip
  set k0 : ℤ := ⌊A⌋ with hk0def
  set k1 : ℤ := ⌊B⌋ with hk1def
  set ks : Finset ℤ := Finset.Icc k0 k1 with hksdef
  set M : ℝ := max |A| |B| with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hXpos : (0 : ℝ) < (χ.conductor : ℝ) * (M + 2) := by positivity
  have hsub : S ⊆ ks.biUnion (fun k : ℤ => s (k : ℝ)) := by
    intro n hn
    obtain ⟨hAn, hnB⟩ := hS n hn
    have hk0n : k0 ≤ ⌊Z.γ n⌋ := by
      rw [hk0def]; exact Int.floor_mono hAn
    have hnk1 : ⌊Z.γ n⌋ ≤ k1 := by
      rw [hk1def]; exact Int.floor_mono hnB
    refine Finset.mem_biUnion.mpr ⟨⌊Z.γ n⌋, ?_, ?_⟩
    · rw [hksdef, Finset.mem_Icc]
      exact ⟨hk0n, hnk1⟩
    · rw [hs ((⌊Z.γ n⌋ : ℤ) : ℝ)]
      exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hk0l : (A - 1 : ℝ) < (k0 : ℝ) := by
    have h := Int.lt_floor_add_one A
    rw [hk0def]
    linarith
  have hk1l : (k1 : ℝ) ≤ B := by
    have h := Int.floor_le B
    rw [hk1def]
    exact h
  have hterm : ∀ k ∈ ks, ((s (k : ℝ)).card : ℝ)
      ≤ 2 * C * Real.log ((χ.conductor : ℝ) * (M + 2)) := by
    intro k hk
    rw [hksdef, Finset.mem_Icc] at hk
    have hkA : A - 1 < (k : ℝ) := lt_of_lt_of_le hk0l (by exact_mod_cast hk.1)
    have hkB : (k : ℝ) ≤ B := le_trans (by exact_mod_cast hk.2) hk1l
    have hAM : |A| ≤ M := by rw [hMdef]; exact le_max_left _ _
    have hBM : |B| ≤ M := by rw [hMdef]; exact le_max_right _ _
    have hkM : |(k : ℝ)| ≤ M + 1 := by
      rw [abs_le]
      constructor
      · have h1 : -M ≤ A := (abs_le.mp hAM).1
        linarith
      · have h2 : B ≤ M := le_trans (le_abs_self B) hBM
        linarith
    have hlog_le : Real.log ((χ.conductor : ℝ) * (|(k : ℝ)| + 2))
        ≤ 2 * Real.log ((χ.conductor : ℝ) * (M + 2)) := by
      have hstep1 : (χ.conductor : ℝ) * (|(k : ℝ)| + 2)
          ≤ 2 * ((χ.conductor : ℝ) * (M + 2)) := by
        have h2 : |(k : ℝ)| + 2 ≤ 2 * (M + 2) := by
          linarith [abs_nonneg (k : ℝ)]
        nlinarith [hd1, hM0]
      have hstep2 : Real.log ((χ.conductor : ℝ) * (|(k : ℝ)| + 2))
          ≤ Real.log (2 * ((χ.conductor : ℝ) * (M + 2))) := by
        refine Real.log_le_log ?_ hstep1
        positivity
      have hsplit : Real.log (2 * ((χ.conductor : ℝ) * (M + 2)))
          = Real.log 2 + Real.log ((χ.conductor : ℝ) * (M + 2)) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hXpos)]
      have hlog2 : Real.log 2 ≤ Real.log ((χ.conductor : ℝ) * (M + 2)) := by
        refine Real.log_le_log (by norm_num) ?_
        nlinarith [hd1, hM0]
      linarith
    calc ((s (k : ℝ)).card : ℝ)
        ≤ C * Real.log ((χ.conductor : ℝ) * (|(k : ℝ)| + 2)) := hcard (k : ℝ)
      _ ≤ C * (2 * Real.log ((χ.conductor : ℝ) * (M + 2))) := by
          exact mul_le_mul_of_nonneg_left hlog_le hC0
      _ = 2 * C * Real.log ((χ.conductor : ℝ) * (M + 2)) := by ring
  set tfun : ℤ → Finset ℤ := fun k => s (k : ℝ) with htfundef
  have hS_le : (S.card : ℝ) ≤ ∑ k ∈ ks, ((s (k : ℝ)).card : ℝ) := by
    have h1 : S.card ≤ (ks.biUnion tfun).card := Finset.card_le_card hsub
    have h2 : (ks.biUnion tfun).card ≤ ∑ k ∈ ks, (tfun k).card := Finset.card_biUnion_le
    calc (S.card : ℝ) ≤ ((ks.biUnion tfun).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ k ∈ ks, ((tfun k).card : ℝ) := by exact_mod_cast h2
      _ = ∑ k ∈ ks, ((s (k : ℝ)).card : ℝ) := by rw [htfundef]
  have hsum_le : ∑ k ∈ ks, ((s (k : ℝ)).card : ℝ)
      ≤ (ks.card : ℝ) * (2 * C * Real.log ((χ.conductor : ℝ) * (M + 2))) := by
    calc ∑ k ∈ ks, ((s (k : ℝ)).card : ℝ)
        ≤ ∑ _k ∈ ks, (2 * C * Real.log ((χ.conductor : ℝ) * (M + 2))) :=
          Finset.sum_le_sum hterm
      _ = (ks.card : ℝ) * (2 * C * Real.log ((χ.conductor : ℝ) * (M + 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hk0k1 : k0 ≤ k1 := Int.floor_mono hAB
  have hks_nonneg : (0 : ℤ) ≤ k1 + 1 - k0 := by omega
  have hcard_ks : (ks.card : ℝ) ≤ B - A + 2 := by
    rw [hksdef, Int.card_Icc]
    have hcast : (((k1 + 1 - k0).toNat : ℕ) : ℝ) = ((k1 + 1 - k0 : ℤ) : ℝ) := by
      have h := Int.toNat_of_nonneg hks_nonneg
      exact_mod_cast h
    rw [hcast]
    push_cast
    linarith
  calc (S.card : ℝ) ≤ ∑ k ∈ ks, ((s (k : ℝ)).card : ℝ) := hS_le
    _ ≤ (ks.card : ℝ) * (2 * C * Real.log ((χ.conductor : ℝ) * (M + 2))) := hsum_le
    _ ≤ (B - A + 2) * (2 * C * Real.log ((χ.conductor : ℝ) * (M + 2))) := by
        refine mul_le_mul_of_nonneg_right hcard_ks ?_
        have h1 : (1 : ℝ) ≤ (χ.conductor : ℝ) * (M + 2) := by nlinarith [hd1, hM0]
        exact mul_nonneg (by positivity) (Real.log_nonneg h1)
    _ = 2 * C * (B - A + 2) * Real.log ((χ.conductor : ℝ) * (M + 2)) := by ring

end BandCollapse