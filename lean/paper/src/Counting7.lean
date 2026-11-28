import Counting6
import Mathlib

/-!
# Proposition 3.5: empty families

Two vanishing statements that any exact count of the admissible set needs:
the minus family `m + n = kN` is empty once `kN > 2X` (both entries are at
most `X`), and the plus family `n = m + kN` is empty once `kN > X - 1`.
Together they bound how many `k` contribute, which is what turns the formal
sum over all `k` into the finite sum of Proposition 3.5. -/

namespace BandCollapse

/-- **The minus family is empty once `2X < kN`.** -/
theorem minusFamily_eq_empty {N k X : ℕ} (h : 2 * X < k * N) :
    minusFamily N k X = ∅ := by
  unfold minusFamily
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨m, n⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne⟩ := hp
  omega

/-- **The plus family is empty once `X < kN`.** -/
theorem plusFamily_eq_empty {N k X : ℕ} (h : X < k * N) :
    plusFamily N k X = ∅ := by
  unfold plusFamily
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨m, n⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum⟩ := hp
  omega

end BandCollapse