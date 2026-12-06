import HexagonBuchstab
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorization.Basic
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabUniform

/-! # The rough-number count for the Buchstab parameter of Hexagon -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace BandCollapse

/-- The functions constructed in the two libraries agree on the counting domain. -/
theorem buchstab_eq_counting_function {u : ℝ} (hu : 1≤u) :
    buchstab u = LiLiuPrereqBuchstab.buchstab u :=
  buchstab_eq_of_integral_equation LiLiuPrereqBuchstab.buchstab
    (fun _ hw => LiLiuPrereqBuchstab.buchstab_eq_one_div hw.1 hw.2)
    (fun _ hw => LiLiuPrereqBuchstab.mul_buchstab_eq_integral hw) u hu


/-- Coprimality to the primorial uses every prime up to z, inclusively. -/
theorem hexagon_coprime_primorial_iff (m z : ℕ) :
    m.Coprime (primorial z) ↔ LiLiuPrereqBuchstab.Rough (z+1 : ℕ) m := by
  constructor
  · intro cop p prime divides
    by_contra! small
    have lt : p < z+1 := by exact_mod_cast small
    have le : p ≤ z := by omega
    have d := Nat.dvd_gcd divides (prime.dvd_primorial_iff.mpr le)
    exact prime.not_dvd_one (cop.gcd_eq_one ▸ d)
  · intro rough
    apply Nat.coprime_of_dvd
    intro p prime pm pz
    have hi : z+1 ≤ p := by exact_mod_cast rough p prime pm
    have lo := prime.dvd_primorial_iff.mp pz
    omega

/-- Changing the roughness convention at a single integer endpoint costs
at most the number of its multiples. This includes the case where z is prime. -/
theorem hexagon_rough_endpoint_loss (x : ℝ) (z : ℕ) :
    LiLiuPrereqBuchstab.roughCount x z ≤
      LiLiuPrereqBuchstab.roughCount x (z+1 : ℕ) + ⌊x⌋₊ / z := by
  classical
  let A := LiLiuPrereqBuchstab.roughNumbers x z
  let B := LiLiuPrereqBuchstab.roughNumbers x (z+1 : ℕ)
  have ba : B ⊆ A := LiLiuPrereqBuchstab.roughNumbers_mono (by exact_mod_cast Nat.le_succ z)
  have extra : A \ B ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => z ∣ n) := by
    intro n hn
    obtain ⟨ha,nb⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨pos,nx,old⟩ := LiLiuPrereqBuchstab.mem_roughNumbers.mp ha
    have hnot : ¬ LiLiuPrereqBuchstab.Rough (z+1 : ℕ) n :=
      fun h => nb (LiLiuPrereqBuchstab.mem_roughNumbers.mpr ⟨pos,nx,h⟩)
    unfold LiLiuPrereqBuchstab.Rough at hnot
    push Not at hnot
    obtain ⟨p,hp,pn,small⟩ := hnot
    have lo : z ≤ p := by exact_mod_cast old p hp pn
    have hi : p < z+1 := by exact_mod_cast small
    have same : z=p := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pos,Nat.le_floor nx⟩,same ▸ pn⟩
  have bound := Finset.card_le_card extra
  rw [Nat.Ioc_filter_dvd_card_eq_div] at bound
  have add := Finset.card_sdiff_add_card_eq_card ba
  change A.card ≤ B.card + _
  omega

/-- At each fixed u>1 the number of positive integers up to z^u whose prime
divisors are all at least z is asymptotic to ω(u) z^u / log z. -/
theorem hexagon_rough_count_limit (u : ℝ) (hu : 1<u) :
    Tendsto (fun z : ℝ =>
      (LiLiuPrereqBuchstab.roughCount (z ^ u) z : ℝ) / (buchstab u * z ^ u / Real.log z))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε εpos
  let M := max 2 ⌈u⌉₊
  have hM : 2 ≤ M := le_max_left _ _
  have huM : u ≤ (M:ℝ) :=
    (Nat.le_ceil u).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨X, _, bound⟩ := LiLiuPrereqBuchstab.roughCount_uniform_buchstab_fixed M hM hu εpos
  have grow : Tendsto (fun z : ℝ => z^u) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ),grow.eventually (eventually_ge_atTop X)] with z hz zX
  obtain ⟨_, err⟩ := bound _ zX u ⟨le_rfl,huM⟩
  have zpos : 0<z := by linarith
  have upos : u ≠ 0 := by linarith
  have root : (z^u)^(1/u) = z := by
    rw [← Real.rpow_mul zpos.le, mul_one_div_cancel upos,Real.rpow_one]
  rw [root,Real.log_rpow zpos,← buchstab_eq_counting_function hu.le] at err
  have main : u * buchstab u * z^u / (u*Real.log z) = buchstab u * z^u / Real.log z := by
    field_simp
  simpa only [main,Real.dist_eq] using err


/-- The cutoff can move by any fixed positive multiplicative factor. The
uniform Buchstab estimate controls the slightly varying exponent. -/
theorem hexagon_rough_rescaled_count_limit {c u : ℝ} (hc : 0 < c) (hu : 1 < u) :
    Tendsto (fun z : ℝ => (LiLiuPrereqBuchstab.roughCount (c*z^u) z : ℝ) *
      Real.log z / z^u) atTop (𝓝 (c * buchstab u)) := by
  let v := fun z : ℝ => u + Real.log c / Real.log z
  let x := fun z : ℝ => c*z^u
  let w := LiLiuPrereqBuchstab.buchstab
  have hv : Tendsto v atTop (𝓝 u) := by
    simpa [v] using (tendsto_const_nhds (x:=u)).add
      ((tendsto_const_nhds (x:=Real.log c)).div_atTop Real.tendsto_log_atTop)
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (show 0 < u by linarith)).const_mul_atTop hc
  let M := max 2 (⌈u⌉₊+1)
  have huM : u < (M:ℝ) := by
    have h := Nat.le_ceil u
    have hi : (⌈u⌉₊:ℝ)+1 ≤ M := by exact_mod_cast le_max_right 2 (⌈u⌉₊+1)
    linarith
  have hvbounds : ∀ᶠ z in atTop, v z ∈ Icc ((1+u)/2) (M:ℝ) :=
    (hv.eventually (lt_mem_nhds (show (1+u)/2<u by linarith))).and
      (hv.eventually (gt_mem_nhds huM)) |>.mono fun _ ⟨a,b⟩ => ⟨a.le,b.le⟩
  have hlog (z : ℝ) (hz : 1 < z) : Real.log (x z) = v z * Real.log z := by
    have pos : 0 < z := by linarith
    rw [show x z = c*z^u from rfl,Real.log_mul hc.ne' (Real.rpow_pos_of_pos pos _).ne',
      Real.log_rpow pos]
    dsimp [v]
    field_simp [(Real.log_pos hz).ne']
    <;> ring
  have hratio : Tendsto (fun z : ℝ => (LiLiuPrereqBuchstab.roughCount (x z) z : ℝ) /
      (w (v z) * x z / Real.log z)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε epos
    obtain ⟨X, _, bound⟩ := LiLiuPrereqBuchstab.roughCount_uniform_buchstab_fixed
      M (le_max_left _ _) (show 1 < (1+u)/2 by linarith) epos
    filter_upwards [eventually_gt_atTop (1:ℝ),hvbounds,hx.eventually (eventually_ge_atTop X)]
      with z hz vb big
    have vp : 0<v z := by linarith [vb.1]
    have zp : 0<z := by linarith
    have xp : 0<x z := mul_pos hc (Real.rpow_pos_of_pos zp _)
    have root : (x z)^(1/v z) = z := by
      calc
        _ = Real.exp (v z * Real.log z * (1/v z)) := by rw [Real.rpow_def_of_pos xp,hlog z hz]
        _ = Real.exp (Real.log z) := by congr 1; field_simp [vp.ne']
        _ = z := Real.exp_log zp
    obtain ⟨_, err⟩ := bound _ big _ vb
    rw [root,hlog z hz] at err
    have normalization : v z * w (v z) * x z / (v z * Real.log z) =
        w (v z) * x z / Real.log z := by field_simp
    simpa only [← normalization,Real.dist_eq,w] using err
  have hw : Tendsto (fun z => w (v z)) atTop (𝓝 (w u)) :=
    LiLiuPrereqBuchstab.continuous_buchstab.continuousAt.tendsto.comp hv
  rw [buchstab_eq_counting_function hu.le]
  apply (show Tendsto _ _ (𝓝 (c*w u)) from by simpa using hratio.mul (hw.const_mul c)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),hvbounds] with z hz vb
  have zp : 0<z := by linarith
  have wp : 0<w (v z) := LiLiuPrereqBuchstab.buchstab_pos (by linarith [vb.1])
  dsimp only [x]
  field_simp [wp.ne',hc.ne',(Real.rpow_pos_of_pos zp u).ne',(Real.log_pos hz).ne']

end BandCollapse
