import CertificatePackedData
import CertificateRationalMesh

/-! # Validating the order and support of a packed witness mesh -/
set_option autoImplicit false
namespace BandCollapse

private def blockOrdered (bits w : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => blockOrdered bits w k &&
      decide ((w >>> (bits*k)) % 2^bits < (w >>> (bits*(k+1))) % 2^bits)

private theorem blockOrdered_lt {bits w n i : ℕ} (hn : blockOrdered bits w n = true) (hi : i<n) :
    (w >>> (bits*i)) % 2^bits < (w >>> (bits*(i+1))) % 2^bits := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [blockOrdered,Bool.and_eq_true,decide_eq_true_eq] at hn
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih hn.1 h
    · exact hn.2

/-- Check each adjacent pair inside a leaf and across the two child
blocks. The cached split index is verified at each branch. -/
def SampleTree.ordered (bits : ℕ) : SampleTree → Bool
  | .leaf n w => decide (0<n) && blockOrdered bits w (n-1)
  | .progression n _ step _ _ => decide (0<n ∧ 0<step)
  | .branch k l r => decide (0<k ∧ k=l.count) && l.ordered bits && r.ordered bits &&
      decide (l.word bits (k-1) < r.word bits 0)

private theorem ordered_adjacent (tree : SampleTree) (bits i : ℕ)
    (ht : tree.ordered bits = true) (hi : i+1 < tree.count) :
    tree.word bits i < tree.word bits (i+1) := by
  induction tree generalizing i with
  | leaf n w =>
    simp only [SampleTree.ordered,Bool.and_eq_true] at ht
    exact blockOrdered_lt ht.2 (by change i+1<n at hi; omega)
  | progression n start step bits w =>
    change decide (0<n ∧ 0<step) = true at ht
    have hp := (of_decide_eq_true ht).2
    simp only [SampleTree.word,Nat.add_mul,one_mul]
    have hmod := Nat.mod_lt ((w >>> (bits*i)) % 2^bits) hp
    omega
  | branch k l r il ir =>
    simp only [SampleTree.ordered,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hk,he⟩,hl⟩,hr⟩,hc⟩ := ht
    change i+1 < k+r.count at hi
    simp only [SampleTree.word]
    by_cases h : i+1<k
    · rw [ite_eq_left (by omega : i<k),ite_eq_left h]
      exact il i hl (he ▸ h)
    by_cases h' : i<k
    · rw [ite_eq_left h',ite_eq_right h]
      have eq : i+1=k := by omega
      simpa [eq,show k-1=i by omega] using hc
    rw [ite_eq_right h',ite_eq_right h,show i+1-k=(i-k)+1 by omega]
    exact ir (i-k) hr (by omega)

/-- The executable adjacency test gives the exact strict ordering needed
by the real and rational nodal-window theorems. -/
theorem sampleVector_strictMono {v : SampleVector} (h : v.data.ordered v.bits = true) :
    StrictMonoOn v.val (Set.Iic (v.data.count-1)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro i hi
  have ht := ordered_adjacent v.data v.bits i h (by omega)
  unfold SampleVector.val SampleVector.numerator
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast sub_lt_sub_right (Int.ofNat_lt.mpr ht) ((2:ℤ)^(v.bits-1))

end BandCollapse
