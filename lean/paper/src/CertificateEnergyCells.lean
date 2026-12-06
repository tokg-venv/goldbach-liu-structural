import CertificateEnergyGrid
import CertificateComponents

/-! # Upper bounds for the actual cells of the two numerical energies -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Exact unweighted square moment of the lower physical interpolant. -/
def lowerCellMoment (a b u v : ℚ) : ℚ :=
  let s := (v-u)/(b-a)
  let l := (u-s*(a+a))/2
  let r := (u-s*(a+b))/2
  (b-a)/3*(l^2+l*r+r^2)

/-- Exact unweighted cubic moment for an upper-window slope. -/
def upperCellMoment (a b u v : ℚ) : ℚ :=
  ((v-u)/(b-a))^2*((b^4-a^4)/4)

private theorem lower_cell_majorant {α : ℝ} {a b u v W : ℚ} (ha : 0<a) (hab : a≤b)
    (hα : 0≤α) (hs : α≤1/8)
    (hw : (b:ℝ)^(2*α)/(1+(b:ℝ)^(-2*((1/8:ℝ)-α))) ≤ (W:ℝ)) :
    (∫ m in Set.Icc (a:ℝ) (b:ℝ), m^(2*α)/(1+m^(-2*((1/8:ℝ)-α))) *
      (((u:ℝ)-(v-u)/(b-a)*(a+m))/2)^2) ≤ ((W*lowerCellMoment a b u v:ℚ):ℝ) := by
  let s : ℝ := ((v:ℝ)-u)/(b-a)
  let c : ℝ := ((u:ℝ)-s*a)/2
  let d : ℝ := -s/2
  have id (m : ℝ) : ((u:ℝ)-(v-u)/(b-a)*(a+m))/2=c+d*m := by dsimp [c,d,s]; ring
  have h := (physical_cell_energy_enclosure hα hs (Rat.cast_pos.mpr ha) (Rat.cast_le.mpr hab) c d).2
  have bm : (0:ℝ)≤(((b:ℝ)-a)/3*((c+d*a)^2+(c+d*a)*(c+d*b)+(c+d*b)^2)) := by
    apply mul_nonneg (by have hb := (Rat.cast_le (K:=ℝ)).mpr hab; linarith)
    nlinarith only [sq_nonneg (c+d*(a:ℝ)),sq_nonneg (c+d*(b:ℝ)),sq_nonneg ((c+d*(a:ℝ))+(c+d*(b:ℝ)))]
  simp_rw [id]
  apply h.trans
  have ub := mul_le_mul_of_nonneg_right hw bm
  convert ub using 1
  unfold lowerCellMoment
  push_cast
  dsimp only [c,d,s]
  ring

private theorem upper_cell_majorant {N : ℕ} {α : ℝ} {a b u v g W : ℚ} (hg : 0<g)
    (hga : g≤a) (hab : a≤b)
    (hN : 0<N) (hW : ∀ y ∈ Set.Icc (a:ℝ) (b:ℝ),
      (N*y)^(2*α)/(1+(N*y)^(-2*((1/8:ℝ)-α))) ≤ (W:ℝ)) :
    (((v:ℝ)-u)/(b-a))^2*(∫ y in Set.Icc (a:ℝ) (b:ℝ), rieszIntervalWeight N α (1/8) g y) ≤
      ((W*upperCellMoment a b u v:ℚ):ℝ) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have intle := setIntegral_mono_on
    ((rieszIntervalWeight_continuous hN' (Rat.cast_pos.mpr hg) α (1/8)).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (a:ℝ)) (b := (b:ℝ))))
    (show IntegrableOn (fun y : ℝ => (W:ℝ)*y^3) (Set.Icc (a:ℝ) b) volume from
      (show ContinuousOn (fun y : ℝ => (W:ℝ)*y^3) (Set.Icc (a:ℝ) b) by fun_prop).integrableOn_compact isCompact_Icc) measurableSet_Icc
    (fun y hy => by
      have hy' : (g:ℝ)≤y := (Rat.cast_le.mpr hga).trans hy.1
      rw [rieszIntervalWeight,max_eq_right hy']
      calc _ = ((N*y)^(2*α) / (1+(N*y)^(-2*((1/8:ℝ)-α)))) * y^3 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (hW y hy) (pow_nonneg ((Rat.cast_pos.mpr hg).le.trans hy') _))
  have cubic : (∫ y in Set.Icc (a:ℝ) (b:ℝ), y^3) = ((b:ℝ)^4-(a:ℝ)^4)/4 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (Rat.cast_le.mpr hab),integral_pow]
    norm_num
  rw [integral_const_mul,cubic] at intle
  apply (mul_le_mul_of_nonneg_left intle (sq_nonneg _)).trans_eq
  unfold upperCellMoment
  push_cast
  ring

/-- Parameters connecting one finite root table to the Hardy strip. -/
structure GridSupports (g : EnergyGrid) (α : ℝ) : Prop where
  nonneg : 0≤α
  ordered : α≤1/8
  lowDen : 0<g.lowQ
  highDen : 0<g.highQ
  exponent : 2*α ∈ Set.Icc ((g.lowP:ℝ)/g.lowQ) ((g.highP:ℝ)/g.highQ)
  checked : g.checked 7168=true

/-- Reject indices outside the checked table or endpoints to the left of
the cell. Only the upper estimate itself is used by subsequent sums. -/
def EnergyGrid.endBound (g : EnergyGrid) (b : ℚ) : Option ℚ :=
  let i := energyGridIndex b
  if i<7168 ∧ b≤energyGridPoint i then some (g.upper i) else none

private theorem endBound_sound {g : EnergyGrid} {α : ℝ} (valid : GridSupports g α)
    {b z : ℚ} (h : g.endBound b=some z) {x : ℝ} (hx : 0<x) (hb : x≤b) :
    x^(2*α)/(1+x^(-2*((1/8:ℝ)-α))) ≤ (z:ℝ) := by
  unfold EnergyGrid.endBound at h
  dsimp only at h
  split_ifs at h with bound
  · cases h
    exact energyGrid_upper_sound valid.nonneg valid.ordered valid.lowDen valid.highDen valid.exponent
      valid.checked bound.1 hx (hb.trans (Rat.cast_le.mpr bound.2))

/-- Upper-cell masses are rounded up in units of 2^-48 before summing. -/
def energyCellCeil (g : EnergyGrid) (N : ℕ) (lower : Bool) (a b u v : ℚ) : Option ℤ := do
  let w ← g.endBound (if lower then b else N*b)
  return ⌈w*(if lower then lowerCellMoment a b u v else upperCellMoment a b u v)*2^48⌉

private theorem ceil_energy_bound (w m : ℚ) :
    (w:ℝ)*(m:ℝ) ≤ (⌈w*m*2^48⌉:ℝ)/2^48 := by
  apply (le_div_iff₀ (by norm_num)).mpr
  have h : w*m*(2:ℚ)^(48:ℕ) ≤ (⌈w*m*(2:ℚ)^(48:ℕ)⌉:ℚ) := Int.le_ceil _
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  exact hh

theorem lowerCellCeil_sound {grid : EnergyGrid} {α : ℝ} (valid : GridSupports grid α)
    (N : ℕ) {a b u v : ℚ} (ha : 0<a) (hab : a≤b) {z : ℤ}
    (check : energyCellCeil grid N true a b u v=some z) :
    (∫ m in Set.Icc (a:ℝ) (b:ℝ), m^(2*α)/(1+m^(-2*((1/8:ℝ)-α))) *
      (((u:ℝ)-(v-u)/(b-a)*(a+m))/2)^2) ≤ (z:ℝ)/2^48 := by
  cases h : grid.endBound b with
  | none => simp [energyCellCeil,h] at check
  | some w =>
    simp [energyCellCeil,h] at check
    subst z
    have ubd := endBound_sound valid h (Rat.cast_pos.mpr (ha.trans_le hab)) le_rfl
    exact (lower_cell_majorant (u:=u) (v:=v) ha hab valid.nonneg valid.ordered ubd).trans
      (by simpa only [Rat.cast_mul] using ceil_energy_bound w (lowerCellMoment a b u v))

theorem upperCellCeil_sound {grid : EnergyGrid} {α : ℝ} (valid : GridSupports grid α)
    {N : ℕ} (hN : 0<N) {a b u v g : ℚ} (hg : 0<g) (hga : g≤a) (hab : a≤b) {z : ℤ}
    (check : energyCellCeil grid N false a b u v=some z) :
    (((v:ℝ)-u)/(b-a))^2*(∫ y in Set.Icc (a:ℝ) (b:ℝ), rieszIntervalWeight N α (1/8) g y) ≤
      (z:ℝ)/2^48 := by
  cases h : grid.endBound ((N:ℚ)*b) with
  | none => simp [energyCellCeil,h] at check
  | some w =>
    simp [energyCellCeil,h] at check
    subst z
    apply (upper_cell_majorant hg hga hab hN (u:=u) (v:=v) (W:=w) ?_).trans
    · simpa only [Rat.cast_mul] using ceil_energy_bound w (upperCellMoment a b u v)
    · intro y hy
      have NN : (0:ℝ)<N := by exact_mod_cast hN
      have yy : 0<y := (Rat.cast_pos.mpr (hg.trans_le hga)).trans_le hy.1
      apply endBound_sound valid h (mul_pos NN yy)
      push_cast
      exact mul_le_mul_of_nonneg_left hy.2 NN.le

end BandCollapse
