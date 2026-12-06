import CertificateCommonMeshBounds
import SectionSevenTests

/-! # Signed common-cell contributions of the archived model windows -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- The two directed branches have separate upper-mesh cells. The lower
indices may be chosen independently, including intervals ending at a knot. -/
theorem check_signed_model_cell {d : SectionSevenData} (valid : d.admissible=true) (k : ℕ)
    (ip jp im jm : ℕ) (a b lo hi : ℚ) (scale : ℕ) (hs : 0<scale)
    (ha : 0<a+k) (hb : 0<(k:ℚ)-b) (hab : a≤b)
    (fp : onSegment d.lowerNodes ip (d.modulus*a) (d.modulus*b))
    (fm : onSegment d.lowerNodes im (d.modulus*b) (d.modulus*a))
    (gp : onSegment d.upperNodes jp (a+k) (b+k))
    (gm : onSegment d.upperNodes jm (k-b) (k-a))
    (bounds : let P := commonCellBand d k true ip jp (a+k) (b+k) scale
              let M := commonCellBand d k false im jm (k-b) (k-a) scale
              lo≤P.1-M.2 ∧ P.2-M.1≤hi) :
    modelShiftPortion d k a b ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  let P := commonCellBand d k true ip jp (a+k) (b+k) scale
  let M := commonCellBand d k false im jm (k-b) (k-a) scale
  have p := check_common_cell valid k true ip jp (a+k) (b+k) P.1 P.2 scale hs ha
    (add_le_add_left hab _) (by simp only [shiftSlope,ite_true]; convert fp using 1 <;> ring) gp ⟨le_rfl,le_rfl⟩
  have m := check_common_cell valid k false im jm (k-b) (k-a) M.1 M.2 scale hs hb
    (sub_le_sub_left hab _) (by simp only [shiftSlope,Bool.false_eq_true,ite_false]; convert fm using 1 <;> ring) gm ⟨le_rfl,le_rfl⟩
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_natCast] at p m
  rw [modelShiftPortion_eq_branches d k (Rat.cast_le.mpr hab)]
  have L : (lo:ℝ)≤(P.1:ℝ)-M.2 := by exact_mod_cast bounds.1
  have U : (P.2:ℝ)-(M.1:ℝ)≤hi := by exact_mod_cast bounds.2
  exact ⟨L.trans (sub_le_sub p.1 m.2),(sub_le_sub p.2 m.1).trans U⟩

/-- The shared physical cell is 3 ≤ Nu ≤ 13/4, including both endpoints. -/
theorem model_first_shift_cell_40022 :
    modelShiftPortion witness40022 1 ((3/40022:ℚ):ℝ) (((13/4)/40022:ℚ):ℝ) ∈
      Set.Icc ((3428239358047773/10^24:ℚ):ℝ) ((3428239358047774/10^24:ℚ):ℝ) :=
  check_signed_model_cell witness40022_admissible 1 18 2016 18 2013
    (3/40022) ((13/4)/40022) ((3428239358047773)/10^24) ((3428239358047774)/10^24) (2^128)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model_first_shift_cell_90014 :
    modelShiftPortion witness90014 1 ((3/90014:ℚ):ℝ) (((13/4)/90014:ℚ):ℝ) ∈
      Set.Icc ((5110743540043951/10^24:ℚ):ℝ) ((5110743540043952/10^24:ℚ):ℝ) :=
  check_signed_model_cell witness90014_admissible 1 18 2025 18 2023
    (3/90014) ((13/4)/90014) ((5110743540043951)/10^24) ((5110743540043952)/10^24) (2^128)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model_first_shift_cell_90026 :
    modelShiftPortion witness90026 1 ((3/90026:ℚ):ℝ) (((13/4)/90026:ℚ):ℝ) ∈
      Set.Icc ((6425024967854383/10^24:ℚ):ℝ) ((6425024967854384/10^24:ℚ):ℝ) :=
  check_signed_model_cell witness90026_admissible 1 18 2025 18 2023
    (3/90026) ((13/4)/90026) ((6425024967854383)/10^24) ((6425024967854384)/10^24) (2^128)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BandCollapse
