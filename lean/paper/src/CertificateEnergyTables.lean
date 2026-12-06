import CertificateEnergyCells
namespace BandCollapse

noncomputable def grid40022 : EnergyGrid := energy_grid 10 53 47 249
noncomputable def grid90014_90026 : EnergyGrid := energy_grid 44 251 27 154

check_energy_grid grid40022_all on grid40022
check_energy_grid grid90014_90026_all on grid90014_90026
theorem grid_supports_40022 : GridSupports grid40022 (1/Real.log 40022) := by
  have hl := log_40022_enclosure.1
  have hh : 8<Real.log 40022 := by linarith
  exact ⟨by positivity, (one_div_lt_one_div_of_lt (by norm_num) hh).le, by decide, by decide,
    by rw [show grid40022.lowP=10 by rfl,show grid40022.lowQ=53 by rfl,show grid40022.highP=47 by rfl,show grid40022.highQ=249 by rfl]; norm_num only [Nat.cast_ofNat,mul_one_div]; exact window_exponent_40022, grid40022_all⟩

theorem grid_supports_90014 : GridSupports grid90014_90026 (1/Real.log 90014) := by
  have hl := log_90014_enclosure.1
  have hh : 8<Real.log 90014 := by linarith
  exact ⟨by positivity, (one_div_lt_one_div_of_lt (by norm_num) hh).le, by decide, by decide,
    by rw [show grid90014_90026.lowP=44 by rfl,show grid90014_90026.lowQ=251 by rfl,show grid90014_90026.highP=27 by rfl,show grid90014_90026.highQ=154 by rfl]; norm_num only [Nat.cast_ofNat,mul_one_div]; exact window_exponent_90014, grid90014_90026_all⟩

theorem grid_supports_90026 : GridSupports grid90014_90026 (1/Real.log 90026) := by
  have hl := log_90026_enclosure.1
  have hh : 8<Real.log 90026 := by linarith
  exact ⟨by positivity, (one_div_lt_one_div_of_lt (by norm_num) hh).le, by decide, by decide,
    by rw [show grid90014_90026.lowP=44 by rfl,show grid90014_90026.lowQ=251 by rfl,show grid90014_90026.highP=27 by rfl,show grid90014_90026.highQ=154 by rfl]; norm_num only [Nat.cast_ofNat,mul_one_div]; exact window_exponent_90026, grid90014_90026_all⟩

end BandCollapse
