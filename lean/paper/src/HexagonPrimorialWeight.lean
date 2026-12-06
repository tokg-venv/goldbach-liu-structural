import HexagonWeightedRough

/-! # The smoothed count for the full primorial cutoff -/
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BandCollapse
open LiLiuPrereqBuchstab (roughNumbers roughCount mem_roughNumbers roughNumbers_mono)

/-- Exact finite comparison of the two sieve conventions, allowing a real
cutoff and a signed weight. Only multiples of the boundary prime can be lost. -/
theorem hexagon_weighted_cutoff_error {x z C : ℝ} (hx : 0 ≤ x) (hz : 2 ≤ z)
    (f : ℕ → ℝ) (hC : 0 ≤ C) (hf : ∀ n ∈ roughNumbers x z, |f n| ≤ C) :
    |(∑ n ∈ roughNumbers x z, f n) - ∑ n ∈ roughNumbers x (⌊z⌋₊+1 : ℕ), f n| ≤
      C * (2*x/z) := by
  classical
  let q := ⌊z⌋₊
  let A := roughNumbers x z
  let B := roughNumbers x (q+1 : ℕ)
  let D := roughNumbers x q
  have iz : (q:ℝ) ≤ z := Nat.floor_le (by linarith)
  have zi : z < (q:ℝ)+1 := Nat.lt_floor_add_one z
  have ba : B ⊆ A := roughNumbers_mono (by exact_mod_cast zi.le)
  have ad : A ⊆ D := roughNumbers_mono iz
  have bd := Finset.Subset.trans ba ad
  have card : (A \ B).card ≤ ⌊x⌋₊ / q := by
    have sub := Finset.card_le_card ad
    have join := Finset.card_sdiff_add_card_eq_card ba
    have loss := hexagon_rough_endpoint_loss x q
    change D.card ≤ B.card + _ at loss
    omega
  have sum := Finset.sum_sdiff ba (f := f)
  have err : (∑ n ∈ A, f n) - ∑ n ∈ B, f n = ∑ n ∈ A \ B, f n := by linarith
  change |(∑ n ∈ A, f n) - ∑ n ∈ B, f n| ≤ _
  rw [err]
  have qp : 0 < (q:ℝ) := by linarith
  have zp : 0 < z := by linarith
  calc
    _ ≤ ∑ n ∈ A \ B, |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ A \ B, C := Finset.sum_le_sum fun n hn => hf n (Finset.mem_sdiff.mp hn).1
    _ = C * (A \ B).card := by simp [mul_comm]
    _ ≤ C * ((⌊x⌋₊ / q : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast card) hC
    _ ≤ C * ((⌊x⌋₊:ℝ) / q) := mul_le_mul_of_nonneg_left Nat.cast_div_le hC
    _ ≤ C * (x / q) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.floor_le hx) qp.le) hC
    _ ≤ C * (2*x/z) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [div_le_div_iff₀ qp zp]
      calc
        x*z ≤ x*(2*q) := mul_le_mul_of_nonneg_left (by linarith) hx
        _ = _ := by ring

/-- The positive integers up to x coprime to all primes through floor z. -/
def hexagonCoprimeNumbers (x z : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n.Coprime (primorial ⌊z⌋₊))

theorem hexagonCoprimeNumbers_eq (x z : ℝ) :
    hexagonCoprimeNumbers x z = roughNumbers x (⌊z⌋₊+1 : ℕ) := by
  ext n
  rw [hexagonCoprimeNumbers,Finset.mem_filter,Finset.mem_Ioc,mem_roughNumbers,
    hexagon_coprime_primorial_iff]
  constructor
  · rintro ⟨⟨np,nx⟩,rough⟩
    have : 0 ≤ x := by
      by_contra! neg
      rw [Nat.floor_of_nonpos neg.le] at nx
      omega
    exact ⟨np,(Nat.le_floor_iff this).mp nx,rough⟩
  · rintro ⟨np,nx,rough⟩
    exact ⟨⟨np,Nat.le_floor nx⟩,rough⟩

/-- Hexagon (5) for Q equal to the full primorial. The normalizer is log(z)
and the dilation c is independent of z. -/
theorem hexagon_weighted_primorial_limit {u c T : ℝ} (hu : 1 < u) (hc : 0 < c) (hT : 0 < T)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hWT : W T = 0) :
    Tendsto (fun z : ℝ => (∑ n ∈ hexagonCoprimeNumbers (T*(c*z^u)) z, W (n/(c*z^u))) *
      Real.log z / z^u) atTop (𝓝 ((c*buchstab u)*(∫ t in (0:ℝ)..T, W t))) := by
  let base := fun z : ℝ => (∑ n ∈ roughNumbers (T*(c*z^u)) z, W (n/(c*z^u))) * Real.log z / z^u
  let full := fun z : ℝ => (∑ n ∈ hexagonCoprimeNumbers (T*(c*z^u)) z, W (n/(c*z^u))) *
    Real.log z / z^u
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hW.continuous.continuousOn
  have cp : 0 ≤ C := (norm_nonneg (W 0)).trans (bound _ ⟨le_rfl,hT.le⟩)
  have small : Tendsto (fun z : ℝ => Real.log z / z) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r:=1) one_pos).tendsto_div_nhds_zero
  have err : Tendsto (fun z : ℝ => full z-base z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z : ℝ => (C*(2*T*c))*(Real.log z/z)) _ (by simpa using small.const_mul (C*(2*T*c)))
    filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
    have zp : 0<z := by linarith
    have power := Real.rpow_pos_of_pos zp u
    have Y := mul_pos hc power
    have lg : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    obtain h := hexagon_weighted_cutoff_error (x:=T*(c*z^u)) (mul_pos hT Y).le hz
      (fun n => W (n/(c*z^u))) cp (fun n hn => by
        rw [← Real.norm_eq_abs]
        exact bound _ ⟨div_nonneg (Nat.cast_nonneg _) Y.le,
          (div_le_iff₀ Y).mpr (mem_roughNumbers.mp hn).2.1⟩)
    dsimp only [full,base]
    rw [hexagonCoprimeNumbers_eq,Real.norm_eq_abs,← sub_div,← sub_mul,abs_div,abs_mul,
      abs_of_nonneg lg,abs_of_pos power,abs_sub_comm]
    calc
      _ ≤ C*(2*(T*(c*z^u))/z) * Real.log z / z^u := by gcongr
      _ = _ := by field_simp
  have hbase := hexagon_weighted_rough_limit hu hc hT W hW hWT
  simpa [full,base] using err.add hbase
end BandCollapse
