import CertificateWeightInterpolation
import SectionSevenTests

/-! # First interpolated weight subcell of each actual lower window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node40022_0 :
    (⟨23845094890009987586827694662,23845094890009987586827754419⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 40022) (1/4) ((7922303403054590482316882542:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes40022 (i:=11108) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node40022_1 :
    (⟨23845318362374308893432788514,23845318362374308893432848277⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 40022) (1/4) ((7922638573857074433910924446:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes40022 (i:=11109) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node40022_2 :
    (⟨23845541836793120067061133337,23845541836793120067061193102⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 40022) (1/4) ((7922973758839710435023990647:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes40022 (i:=11110) (by decide +kernel)

theorem witness40022_first_weight_subcell {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let S : ℝ := ((2^96:ℕ):ℝ)
    geometricWeight (2/Real.log 40022) (1/4)
      (cellChord (witness40022.lowerNodes.val 0:ℝ) ((7922973758839710435023990647:ℝ)/S) t) ∈
    Set.Icc (cellChord ((23845436823503552190258061717:ℝ)/S) ((23845541836793120067061133337:ℝ)/S) t)
      (cellChord ((23845436827426209083510862235:ℝ)/S) ((23845541844193129462674005458:ℝ)/S) t) := by
  have ep : (witness40022.lowerNodes.val 0) = (7922816251426434199159046144:ℚ)/(2^96:ℕ) := by decide +kernel
  have p := window_exponent_40022
  have raw := archive_weight_subcell (u:=7922816251426434199159046144) (v:=7922973758839710435023990647)
    (by constructor <;> linarith only [p.1,p.2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    node40022_0 node40022_1 node40022_2 ht
  dsimp only at raw ⊢
  rw [ep,Rat.cast_div,Rat.cast_natCast]
  convert raw using 1 <;> norm_num [roundedWeightChord,roundedWeightTangent]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90014_0 :
    (⟨24186907105894968626971226242,24186907105894968626971286900⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90014) (1/4) ((7922303403054590482316882542:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90014 (i:=11108) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90014_1 :
    (⟨24187127990350231970478332838,24187127990350231970478393503⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90014) (1/4) ((7922638573857074433910924446:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90014 (i:=11109) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90014_2 :
    (⟨24187348876762783988503878004,24187348876762783988503938671⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90014) (1/4) ((7922973758839710435023990647:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90014 (i:=11110) (by decide +kernel)

theorem witness90014_first_weight_subcell {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let S : ℝ := ((2^96:ℕ):ℝ)
    geometricWeight (2/Real.log 90014) (1/4)
      (cellChord (witness90014.lowerNodes.val 0:ℝ) ((7922973758839710435023990647:ℝ)/S) t) ∈
    Set.Icc (cellChord ((24187245079608164093479800152:ℝ)/S) ((24187348876762783988503878004:ℝ)/S) t)
      (cellChord ((24187245083524308270990315196:ℝ)/S) ((24187348884150507283395892121:ℝ)/S) t) := by
  have ep : (witness90014.lowerNodes.val 0) = (7922816251426434199159046144:ℚ)/(2^96:ℕ) := by decide +kernel
  have p := window_exponent_90014
  have raw := archive_weight_subcell (u:=7922816251426434199159046144) (v:=7922973758839710435023990647)
    (by constructor <;> linarith only [p.1,p.2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    node90014_0 node90014_1 node90014_2 ht
  dsimp only at raw ⊢
  rw [ep,Rat.cast_div,Rat.cast_natCast]
  convert raw using 1 <;> norm_num [roundedWeightChord,roundedWeightTangent]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90026_0 :
    (⟨24186959261754527953327980073,24186959261754527953328040732⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90026) (1/4) ((7922303403054590482316882542:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90026 (i:=11108) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90026_1 :
    (⟨24187180145817294451075687840,24187180145817294451075748504⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90026) (1/4) ((7922638573857074433910924446:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90026 (i:=11109) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem node90026_2 :
    (⟨24187401031837334712373883323,24187401031837334712373943989⟩ : WeightKnotBand).Covers (2^96)
      (geometricWeight (2/Real.log 90026) (1/4) ((7922973758839710435023990647:ℝ)/(2^96:ℕ))) :=
  checked_archive_weight_node archiveWeightNodes90026 (i:=11110) (by decide +kernel)

theorem witness90026_first_weight_subcell {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let S : ℝ := ((2^96:ℕ):ℝ)
    geometricWeight (2/Real.log 90026) (1/4)
      (cellChord (witness90026.lowerNodes.val 0:ℝ) ((7922973758839710435023990647:ℝ)/S) t) ∈
    Set.Icc (cellChord ((24187297234867160764171277896:ℝ)/S) ((24187401031837334712373883323:ℝ)/S) t)
      (cellChord ((24187297238783304043452364147:ℝ)/S) ((24187401039225056312775047652:ℝ)/S) t) := by
  have ep : (witness90026.lowerNodes.val 0) = (7922816251426434199159046144:ℚ)/(2^96:ℕ) := by decide +kernel
  have p := window_exponent_90026
  have raw := archive_weight_subcell (u:=7922816251426434199159046144) (v:=7922973758839710435023990647)
    (by constructor <;> linarith only [p.1,p.2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    node90026_0 node90026_1 node90026_2 ht
  dsimp only at raw ⊢
  rw [ep,Rat.cast_div,Rat.cast_natCast]
  convert raw using 1 <;> norm_num [roundedWeightChord,roundedWeightTangent]

end BandCollapse
