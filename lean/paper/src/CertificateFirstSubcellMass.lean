import CertificatePhysicalSubcell
import CertificateFirstWeightSubcells

/-! # Enclosures for the energy mass of the first physical subcell at each archived modulus -/
set_option autoImplicit false
namespace BandCollapse

theorem witness40022_first_lower_subcell_energy :
    let y := witness40022.lowerNodes.val 0
    let z := (7922973758839710435023990647:ℚ)/2^96
    z ∈ Set.Icc y (witness40022.lowerNodes.val 1) ∧
      lowerSegmentEnergy witness40022 (1/Real.log 40022) 0 y z ∈
        Set.Icc (↑((166105375909084:ℚ)/10^18 : ℚ):ℝ) (↑((166105375948521:ℚ)/10^18 : ℚ):ℝ) := by
  let y := witness40022.lowerNodes.val 0
  let z := (7922973758839710435023990647:ℚ)/2^96
  let p := (23845436823503552190258061717:ℚ)/2^96
  let q := (23845541836793120067061133337:ℚ)/2^96
  let P := (23845436827426209083510862235:ℚ)/2^96
  let Q := (23845541844193129462674005458:ℚ)/2^96
  have span : z ∈ Set.Icc y (witness40022.lowerNodes.val 1) := by
    constructor <;> decide +kernel
  refine ⟨span,?_⟩
  have weight (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      geometricWeight (2*(1/Real.log 40022)) (1/4) (cellChord (y:ℝ) z t) ∈
        Set.Icc (cellChord (p:ℝ) q t) (cellChord (P:ℝ) Q t) := by
    simpa only [y,z,p,q,P,Q,mul_one_div,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,
      Nat.cast_ofNat] using witness40022_first_weight_subcell ht
  have h := lowerSegmentEnergy_enclose witness40022 (1/Real.log 40022) 0 (by decide +kernel : 0<y) span.1 weight
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (166105375909084:ℚ)/10^18 ≤
    lowerSegmentMoment witness40022 0 y z p q)).trans h.1,
    h.2.trans ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel :
      lowerSegmentMoment witness40022 0 y z P Q ≤ (166105375948521:ℚ)/10^18))⟩

theorem witness90014_first_lower_subcell_energy :
    let y := witness90014.lowerNodes.val 0
    let z := (7922973758839710435023990647:ℚ)/2^96
    z ∈ Set.Icc y (witness90014.lowerNodes.val 1) ∧
      lowerSegmentEnergy witness90014 (1/Real.log 90014) 0 y z ∈
        Set.Icc (↑((376480727267483:ℚ)/10^18 : ℚ):ℝ) (↑((376480727355458:ℚ)/10^18 : ℚ):ℝ) := by
  let y := witness90014.lowerNodes.val 0
  let z := (7922973758839710435023990647:ℚ)/2^96
  let p := (24187245079608164093479800152:ℚ)/2^96
  let q := (24187348876762783988503878004:ℚ)/2^96
  let P := (24187245083524308270990315196:ℚ)/2^96
  let Q := (24187348884150507283395892121:ℚ)/2^96
  have span : z ∈ Set.Icc y (witness90014.lowerNodes.val 1) := by
    constructor <;> decide +kernel
  refine ⟨span,?_⟩
  have weight (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      geometricWeight (2*(1/Real.log 90014)) (1/4) (cellChord (y:ℝ) z t) ∈
        Set.Icc (cellChord (p:ℝ) q t) (cellChord (P:ℝ) Q t) := by
    simpa only [y,z,p,q,P,Q,mul_one_div,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,
      Nat.cast_ofNat] using witness90014_first_weight_subcell ht
  have h := lowerSegmentEnergy_enclose witness90014 (1/Real.log 90014) 0 (by decide +kernel : 0<y) span.1 weight
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (376480727267483:ℚ)/10^18 ≤
    lowerSegmentMoment witness90014 0 y z p q)).trans h.1,
    h.2.trans ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel :
      lowerSegmentMoment witness90014 0 y z P Q ≤ (376480727355458:ℚ)/10^18))⟩

theorem witness90026_first_lower_subcell_energy :
    let y := witness90026.lowerNodes.val 0
    let z := (7922973758839710435023990647:ℚ)/2^96
    z ∈ Set.Icc y (witness90026.lowerNodes.val 1) ∧
      lowerSegmentEnergy witness90026 (1/Real.log 90026) 0 y z ∈
        Set.Icc (↑((653550455118268:ℚ)/10^18 : ℚ):ℝ) (↑((653550455270986:ℚ)/10^18 : ℚ):ℝ) := by
  let y := witness90026.lowerNodes.val 0
  let z := (7922973758839710435023990647:ℚ)/2^96
  let p := (24187297234867160764171277896:ℚ)/2^96
  let q := (24187401031837334712373883323:ℚ)/2^96
  let P := (24187297238783304043452364147:ℚ)/2^96
  let Q := (24187401039225056312775047652:ℚ)/2^96
  have span : z ∈ Set.Icc y (witness90026.lowerNodes.val 1) := by
    constructor <;> decide +kernel
  refine ⟨span,?_⟩
  have weight (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      geometricWeight (2*(1/Real.log 90026)) (1/4) (cellChord (y:ℝ) z t) ∈
        Set.Icc (cellChord (p:ℝ) q t) (cellChord (P:ℝ) Q t) := by
    simpa only [y,z,p,q,P,Q,mul_one_div,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,
      Nat.cast_ofNat] using witness90026_first_weight_subcell ht
  have h := lowerSegmentEnergy_enclose witness90026 (1/Real.log 90026) 0 (by decide +kernel : 0<y) span.1 weight
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (653550455118268:ℚ)/10^18 ≤
    lowerSegmentMoment witness90026 0 y z p q)).trans h.1,
    h.2.trans ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel :
      lowerSegmentMoment witness90026 0 y z P Q ≤ (653550455270986:ℚ)/10^18))⟩

end BandCollapse
