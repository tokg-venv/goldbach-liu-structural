import CertificateUpperEnergy40022To131072
import CertificateUpperEnergy40022To262144
import CertificateUpperEnergy40022To393216
import CertificateUpperEnergy40022To524288
import CertificateUpperEnergy40022To655360
import CertificateUpperEnergy40022To786432
import CertificateUpperEnergy40022To917504
import CertificateUpperEnergy40022Tail

/-! # Sum of the eight disjoint ranges of the archived N = 40022 upper energy -/
set_option autoImplicit false
namespace BandCollapse

theorem upperMass40022To262144 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 262144 1739950128958003 :=
  join_energy_sums (start:=0) (a:=131072) (b:=131072) (l:=1633440775318401) (r:=106509353639602)
    upperMass40022To131072 upperRange40022To262144

theorem upperMass40022To393216 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 393216 1748122579635462 :=
  join_energy_sums (start:=0) (a:=262144) (b:=131072) (l:=1739950128958003) (r:=8172450677459)
    upperMass40022To262144 upperRange40022To393216

theorem upperMass40022To524288 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 524288 1762531238527227 :=
  join_energy_sums (start:=0) (a:=393216) (b:=131072) (l:=1748122579635462) (r:=14408658891765)
    upperMass40022To393216 upperRange40022To524288

theorem upperMass40022To655360 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 655360 1767557496616216 :=
  join_energy_sums (start:=0) (a:=524288) (b:=131072) (l:=1762531238527227) (r:=5026258088989)
    upperMass40022To524288 upperRange40022To655360

theorem upperMass40022To786432 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 786432 1768921820023723 :=
  join_energy_sums (start:=0) (a:=655360) (b:=131072) (l:=1767557496616216) (r:=1364323407507)
    upperMass40022To655360 upperRange40022To786432

theorem upperMass40022To917504 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 917504 1769909595664953 :=
  join_energy_sums (start:=0) (a:=786432) (b:=131072) (l:=1768921820023723) (r:=987775641230)
    upperMass40022To786432 upperRange40022To917504

theorem upperMass40022 :
    EnergySumBound witness40022 (1/Real.log (SectionSevenData.modulus witness40022)) false 0 1004249 1770902259654430 :=
  join_energy_sums (start:=0) (a:=917504) (b:=86745) (l:=1769909595664953) (r:=992663989477)
    upperMass40022To917504 upperRange40022To1004249

theorem witness40022_upper_energy_le :
    witness40022.upperEnergy (1/Real.log 40022) (1/8) ≤ 1.001326 := by
  have h := upperEnergy_le_of_cap (d:=witness40022) (by decide) witness40022_admissible (by decide)
    upperMass40022
  apply h.trans
  norm_num

end BandCollapse
