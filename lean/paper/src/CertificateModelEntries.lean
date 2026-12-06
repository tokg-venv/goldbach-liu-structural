import CertificateModelBounds

/-! # Signed model bounds with separate mesh sizes for the individual shifts -/
set_option autoImplicit false
namespace BandCollapse

/-- Each entry contains a positive number of integration cells and an upper
bound in the units used by `modelContributionCap`. -/
def modelEntriesOK (d : SectionSevenData) (start : ℕ) : List (ℕ × ℤ) → Bool
  | [] => true
  | (parts, cap) :: rest =>
      decide (0 < parts) &&
      (modelContributionCap d parts start).any (fun z => decide (z ≤ cap)) &&
      modelEntriesOK d (start + 1) rest

/-- The checked entries bound a consecutive interval of model shifts. -/
theorem checked_model_entries (d : SectionSevenData) (hn : 0 < d.modulus)
    (valid : d.admissible = true) (start : ℕ) (entries : List (ℕ × ℤ))
    (checks : modelEntriesOK d start entries = true) :
    ModelBlockBound d start entries.length (entries.map Prod.snd).sum := by
  induction entries generalizing start with
  | nil => simp [ModelBlockBound]
  | cons entry rest ih =>
    obtain ⟨parts, cap⟩ := entry
    simp only [modelEntriesOK, Bool.and_eq_true, decide_eq_true_eq] at checks
    have head := check_model_shift hn valid parts start checks.1.1 cap checks.1.2
    have tail := ih (start+1) checks.2
    simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.one_add] using
      join_model_blocks head tail

end BandCollapse
