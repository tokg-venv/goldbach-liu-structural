import LiLiuWidthGrowth

/-! # Monotone witnesses for the original Li–Liu spectral hypothesis -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Filter Set
namespace BandCollapse

/-- Shrinking an eventually positive width preserves the zero-free region.
Divergence on even moduli is needed for the new width to be admissible. -/
private theorem hypothesisS_minorant {h k : ℕ → ℝ} (hs : HypothesisS h)
    (pos : ∀ n, Even n → 4 ≤ n → 0 < k n) (growth : EvenTendstoInfinity k)
    (cap : EvenEventually fun n => k n ≤ h n) : HypothesisS k := by
  have width : EvenEventually fun n => zeroFreeWidth n k ≤ zeroFreeWidth n h := by
    obtain ⟨K, bound⟩ := cap
    refine ⟨max K 4, fun n hn he => ?_⟩
    have four : 4 ≤ n := (le_max_right _ _).trans hn
    have large : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    unfold zeroFreeWidth
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (singularSeries_pos _).le)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pos n he four).le (bound n ((le_max_left _ _).trans hn) he) 2)
      (pow_nonneg (Real.log_nonneg large) _)
  obtain ⟨K, bound⟩ := width.and (hs.1.2.2.and hs.2)
  refine ⟨⟨pos, growth, ⟨K, fun n hn he => ?_⟩⟩, ⟨K, fun n hn he g inst ha q hq => ?_⟩⟩
  · exact (bound n hn he).1.trans (bound n hn he).2.1
  · obtain ⟨small, _, zeroFree⟩ := bound n hn he
    exact zeroFree g inst ha q (by linarith only [small, hq])

/-- If any width works at all, there is a globally nondecreasing one below
any prescribed divergent envelope on the even moduli. The new width also
tends to infinity along all natural numbers. -/
theorem liLiu_some_S_iff_monotone_below (g : ℕ → ℝ) (hg : EvenTendstoInfinity g) :
    (∃ h, HypothesisS h) ↔ ∃ k : ℕ → ℝ, Monotone k ∧ Tendsto k atTop atTop ∧
      EvenEventually (fun n => k n ≤ g n) ∧ HypothesisS k := by
  constructor
  · rintro ⟨h, hs⟩
    let values (n : ℕ) : Set ℝ := {r | ∃ m ≥ n, Even m ∧ r = max 1 (min (h m) (g m))}
    let k (n : ℕ) := sInf (values n)
    have ne (n : ℕ) : (values n).Nonempty :=
      ⟨_, n + n, by omega, ⟨n, rfl⟩, rfl⟩
    have one (n : ℕ) : 1 ∈ lowerBounds (values n) := by
      rintro _ ⟨m, _, _, rfl⟩
      exact le_max_left _ _
    have mono : Monotone k := by
      intro n m hnm
      apply le_csInf (ne m)
      rintro r ⟨j, hj, ev, rfl⟩
      exact csInf_le ⟨1, one n⟩ (show _ ∈ values n from ⟨j, hnm.trans hj, ev, rfl⟩)
    have diverge : Tendsto k atTop atTop := by
      apply tendsto_atTop.mpr
      intro B
      obtain ⟨L, above⟩ := (hs.1.2.1 B).and (hg B)
      filter_upwards [eventually_ge_atTop L] with n hn
      apply le_csInf (ne n)
      rintro r ⟨m, hm, he, rfl⟩
      obtain ⟨bh, bg⟩ := above m (hn.trans hm) he
      exact (le_min bh bg).trans (le_max_right _ _)
    have cap : EvenEventually fun n => k n ≤ h n ∧ k n ≤ g n := by
      obtain ⟨L, above⟩ := (hs.1.2.1 1).and (hg 1)
      refine ⟨L, fun n hn he => ?_⟩
      have least := csInf_le ⟨1, one n⟩ (show max 1 (min (h n) (g n)) ∈ values n from
        ⟨n, le_rfl, he, rfl⟩)
      rw [max_eq_right (le_min (above n hn he).1 (above n hn he).2)] at least
      exact ⟨least.trans (min_le_left _ _), least.trans (min_le_right _ _)⟩
    obtain ⟨L, both⟩ := cap
    refine ⟨k, mono, diverge, ⟨L, fun n hn he => (both n hn he).2⟩,
      hypothesisS_minorant hs (fun n _ _ => zero_lt_one.trans_le (le_csInf (ne n) (one n))) ?_
        ⟨L, fun n hn he => (both n hn he).1⟩⟩
    intro B
    obtain ⟨J, lower⟩ := eventually_atTop.mp (diverge.eventually_ge_atTop B)
    exact ⟨J, fun n hn _ => lower n hn⟩
  · rintro ⟨k, _, _, _, hs⟩
    exact ⟨k, hs⟩

end BandCollapse
