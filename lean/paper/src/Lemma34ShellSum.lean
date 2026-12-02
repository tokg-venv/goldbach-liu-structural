import Lemma34Shell

/-!
# Dyadic shell summation of `1/(1+d)`

For a finite set `S` and `d : ι → ℝ` with `0 ≤ d i < 2^K`,

  Σ_{i∈S} 1/(1+d i) ≤ Σ_{j<K+1} 2(1/2)^j · #{i∈S : d i < 2^j}.

This is the shell-sum step of the proof of (3.9): each shell is bounded by the
local zero count, and the dyadic weights give the geometric sum.
-/

namespace BandCollapse

open scoped BigOperators

theorem sum_inv_one_add_le_shell {ι : Type*} (S : Finset ι) (d : ι → ℝ) (K : ℕ)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hK : ∀ i ∈ S, d i < (2 : ℝ) ^ K) :
    (∑ i ∈ S, (1 : ℝ) / (1 + d i))
      ≤ ∑ j ∈ Finset.range (K + 1), (2 * (1 / 2 : ℝ) ^ j) *
          ((S.filter (fun i => d i < (2 : ℝ) ^ j)).card : ℝ) := by
  classical
  set k : ι → ℕ := fun i => dyadicIndex (d i) with hkdef
  have hk_maps : (S : Set ι).MapsTo k (Finset.range (K + 1)) := by
    intro i hi
    have hdi : d i < (2 : ℝ) ^ K := hK i hi
    have hk_le : k i ≤ K := by
      by_contra hcon
      have hcon' : K < k i := Nat.lt_of_not_le hcon
      have hmin : (2 : ℝ) ^ K ≤ d i :=
        dyadicIndex_min (d i) hcon'
      linarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
  have h1 : (∑ i ∈ S, (1 : ℝ) / (1 + d i))
      ≤ ∑ i ∈ S, 2 * (1 / 2 : ℝ) ^ (k i) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    exact inv_one_add_le_dyadic (hd i hi)
  have h2 : (∑ i ∈ S, 2 * (1 / 2 : ℝ) ^ (k i))
      = ∑ j ∈ Finset.range (K + 1),
          ∑ i ∈ S.filter (fun i => k i = j), 2 * (1 / 2 : ℝ) ^ (k i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (f := fun i => 2 * (1 / 2 : ℝ) ^ (k i)) hk_maps
  have h3 : ∀ j ∈ Finset.range (K + 1),
      (∑ i ∈ S.filter (fun i => k i = j), 2 * (1 / 2 : ℝ) ^ (k i))
        = ((S.filter (fun i => k i = j)).card : ℝ) * (2 * (1 / 2 : ℝ) ^ j) := by
    intro j hj
    rw [Finset.sum_congr rfl ?_]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2]
  have h4 : ∀ j ∈ Finset.range (K + 1),
      ((S.filter (fun i => k i = j)).card : ℝ)
        ≤ ((S.filter (fun i => d i < (2 : ℝ) ^ j)).card : ℝ) := by
    intro j hj
    have hsub : S.filter (fun i => k i = j)
        ⊆ S.filter (fun i => d i < (2 : ℝ) ^ j) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hspec : d i < (2 : ℝ) ^ (k i) := dyadicIndex_spec (d i)
      rw [hi.2] at hspec
      exact hspec
    exact_mod_cast Finset.card_le_card hsub
  calc (∑ i ∈ S, (1 : ℝ) / (1 + d i))
      ≤ ∑ i ∈ S, 2 * (1 / 2 : ℝ) ^ (k i) := h1
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ i ∈ S.filter (fun i => k i = j), 2 * (1 / 2 : ℝ) ^ (k i) := h2
    _ = ∑ j ∈ Finset.range (K + 1),
          ((S.filter (fun i => k i = j)).card : ℝ) * (2 * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_congr rfl h3
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          ((S.filter (fun i => d i < (2 : ℝ) ^ j)).card : ℝ) * (2 * (1 / 2 : ℝ) ^ j) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_right (h4 j hj) (by positivity)
    _ = ∑ j ∈ Finset.range (K + 1), (2 * (1 / 2 : ℝ) ^ j) *
          ((S.filter (fun i => d i < (2 : ℝ) ^ j)).card : ℝ) :=
        Finset.sum_congr rfl (fun j hj => by ring)

end BandCollapse