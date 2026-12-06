import HexagonRowError
import HexagonPrimorialWeight

/-! # From individual rows to the two primorial sums in the Hexagon average -/
set_option autoImplicit false
noncomputable section
open Set Finset Filter
namespace BandCollapse

/-- The signed sum of the actual even row main terms, before taking its limit. -/
def hexagonSieveTotal (M H z : ℝ) (w v : ℝ→ℝ) : ℝ :=
  ∑ a ∈ (range (⌊2*M⌋₊+1)).filter Even,
    hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a (fun x => w (x/M)*v ((x-a)/H))

def oddWindowSum (M : ℝ) (w : ℝ→ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊2*M⌋₊).filter Odd, ConditionalGoldbach.mangoldt m*w (m/M)

/-- Express the full odd-prime factor on the fixed-scale bump with the same
normalization as the short-interval theorem. -/
private theorem oddWindowSum_eq {M : ℝ} (mp : 0<M) (w : ℝ→ℝ)
    (ws : ∀ x, x∉Ioo (1:ℝ) 2 → w x=0) :
    oddWindowSum M w =
    ∑ n ∈ (Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊).filter Odd,
      w (1+((n:ℝ)-M)/(2*M-M))*ArithmeticFunction.vonMangoldt n := by
  unfold oddWindowSum
  have arg (n : ℕ) : 1+((n:ℝ)-M)/(2*M-M)=(n:ℝ)/M := by field_simp; ring
  simp_rw [arg]
  apply sum_congr_of_eq_on_inter
  · intro n hn hout
    obtain ⟨hi,odd⟩ := mem_filter.mp hn
    have nl : n≤⌊M⌋₊ := by
      by_contra! h
      exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩,odd⟩)
    have le := (div_le_one mp).mpr ((Nat.le_floor_iff mp.le).mp nl)
    simp [ws _ (fun h => (not_lt_of_ge le) h.1)]
  · intro n hn hout
    obtain ⟨hi,odd⟩ := mem_filter.mp hn
    exact (hout (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega,(mem_Ioc.mp hi).2⟩,odd⟩)).elim
  · intro n _ _
    dsimp [ConditionalGoldbach.mangoldt]; ring

private theorem sieve_factor_eq (H z : ℝ) (hp : 0<H) (v : ℝ→ℝ)
    (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0) :
    (∑ h ∈ (range (⌊2*H⌋₊+1+1)).filter (fun h => h.Coprime (primorial ⌊z⌋₊)), v (h/H)) =
      ∑ h ∈ hexagonCoprimeNumbers (2*H) z, v (h/H) := by
  unfold hexagonCoprimeNumbers
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro h hh hout
    obtain ⟨_,cp⟩ := mem_filter.mp hh
    by_cases zero : h=0
    · simp [zero,vs 0 (by norm_num)]
    have extra : ⌊2*H⌋₊<h := by
      by_contra! he
      exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero zero,he⟩,cp⟩)
    have real := (Nat.floor_lt (by positivity : 0≤2*H)).mp extra
    exact vs _ (fun inside => (not_lt_of_ge ((le_div_iff₀ hp).mpr real.le)) inside.2)
  · intro h hh hout
    obtain ⟨i,cp⟩ := mem_filter.mp hh
    exact (hout (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp i).2; omega),cp⟩)).elim

/-- Replacing the finite negative row cut by 4M entails at most one extra
index. Its exact finite-grid sum vanishes. -/
private theorem negative_range_eq {M H z : ℝ} (mp : 0<M) (_hp : 0<H)
    (w v : ℝ→ℝ) (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0)
    (q2 : 2≤primorial ⌊z⌋₊) :
    let G := fun t : ℕ => ∑ n ∈ (Finset.Icc 1 ⌊2*M⌋₊).filter Odd,
      ConditionalGoldbach.mangoldt n*w (n/M)*v (((2*n-t:ℕ):ℝ)/H)
    (∑ t ∈ (range (2*⌊2*M⌋₊+1)).filter (fun t => t.Coprime (primorial ⌊z⌋₊)), G t) =
      ∑ t ∈ hexagonCoprimeNumbers (4*M) z, G t := by
  intro G
  have up : 2*⌊2*M⌋₊≤⌊4*M⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast; linarith [Nat.floor_le (by positivity : 0≤2*M)]
  unfold hexagonCoprimeNumbers
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro t ht no
    obtain ⟨r,cp⟩ := mem_filter.mp ht
    have tp : 0<t := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      simp [this,Nat.coprime_zero_left] at cp
      omega
    exact (no (mem_filter.mpr ⟨mem_Ioc.mpr ⟨tp,(by rw [Finset.mem_range] at r; omega)⟩,cp⟩)).elim
  · intro t ht no
    have cp := (mem_filter.mp ht).2
    have extra : 2*⌊2*M⌋₊<t := by
      by_contra! le
      exact no (mem_filter.mpr ⟨mem_range.mpr (by omega),cp⟩)
    apply sum_eq_zero
    intro n hn
    have nu := (mem_Icc.mp (mem_filter.mp hn).1).2
    simp [Nat.sub_eq_zero_of_le (by omega : 2*n≤t),vs 0 (by norm_num)]

/-- An explicit error for substituting the smooth main term in every
negative row of the primorial matrix, keeping the factored positive term. -/
theorem hexagon_primorial_row_sum_error (w v : ℝ→ℝ) (hv : ContDiff ℝ 1 v)
    (ws : ∀ x, x∉Ioo (1:ℝ) 2 → w x=0) (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0)
    (vmass : ∫ y in (1:ℝ)..2, v y=1)
    {W D : ℝ} (wp : 0<W) (dp : 0<D) (cap : ∀ x, |w x|≤W) (lip : ∀ x y, |w x-w y| ≤ D*|x-y|) :
    ∃ C H₀ : ℝ, 0<C ∧ 0<H₀ ∧ ∀ H M z : ℝ, H₀≤H → 2*H≤M → 2≤z →
    |hexagonSieveTotal M H z w v -
      (oddWindowSum M w*(∑ h ∈ hexagonCoprimeNumbers (2*H) z, v (h/H)) -
        H/2*(∑ t ∈ hexagonCoprimeNumbers (4*M) z, w (t/(2*M))))| ≤
      4*M*C*(H^2/M+M^(63/64:ℝ)) := by
  obtain ⟨C,H₀,cp,hp0,row⟩ := hexagon_negative_row_error w v hv
    (fun x hx => ws x (fun h => (not_lt_of_ge hx.le) h.2)) vs vmass wp dp cap lip
  refine ⟨C,H₀,cp,hp0,?_⟩
  intro H M z hH hM hz
  have hp := hp0.trans_le hH
  have mp : 0<M := by linarith
  let q := primorial ⌊z⌋₊
  let U := ⌊2*M⌋₊
  let L := ⌊2*H⌋₊+1
  have two : 2≤⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by push_cast; exact hz)
  have dvd : 2∣q := Nat.prime_two.dvd_primorial_iff.mpr two
  have q2 : 2≤q := Nat.le_of_dvd (primorial_pos _) dvd
  let B := fun (a : ℕ) (x : ℝ) => w (x/M)*v ((x-a)/H)
  have grid (a m : ℕ) : B a m=w (m/M)*v (((m-a:ℕ):ℝ)/H) := by
    by_cases le : a ≤ m
    · simp [B,Nat.cast_sub le]
    · have r : (m:ℝ)≤a := by exact_mod_cast (show m≤a by omega)
      simp [B,Nat.sub_eq_zero_of_le (by omega : m≤a),vs 0 (by norm_num),
        vs _ (fun h => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r) hp.le |>.trans (by norm_num))) h.1)]
  have first := hexagon_sieve_row_identity (L:=L) (U:=U) (even_iff_two_dvd.mpr dvd)
    (fun m => w (m/M)) (fun h => v (h/H)) B grid (fun m hm => by
      apply ws
      have fl : m≤⌊2*H⌋₊ := by dsimp only [L] at hm; omega
      have ml := (Nat.le_floor_iff (by positivity : 0≤2*H)).mp fl
      exact fun h => (not_lt_of_ge ((div_le_one mp).mpr (ml.trans hM))) h.1)
    (by simp [vs 0 (by norm_num)]) (fun h hh => by
      apply vs
      have top : ⌊2*H⌋₊<h := by omega
      have r := (Nat.floor_lt (by positivity : 0≤2*H)).mp top
      exact fun j => (not_lt_of_ge ((le_div_iff₀ hp).mpr r.le)) j.2)
  dsimp only [q,L,U,B] at first
  rw [sieve_factor_eq H z hp v vs,negative_range_eq mp hp w v vs q2] at first
  unfold hexagonSieveTotal
  rw [first]
  let S := hexagonCoprimeNumbers (4*M) z
  let G := fun t : ℕ => ∑ n ∈ (Finset.Icc 1 ⌊2*M⌋₊).filter Odd,
    ConditionalGoldbach.mangoldt n*w (n/M)*v (((2*n-t:ℕ):ℝ)/H)
  change |oddWindowSum M w * _ - (∑ t∈S,G t) -
    (oddWindowSum M w * _ - H/2*∑ t∈S,w (t/(2*M)))| ≤ _
  rw [show ∀ x y z : ℝ,x-y-(x-z)= -(y-z) by intros; ring,abs_neg,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have terms (t : ℕ) (ht : t∈S) := row H M hH (by linarith) t
    ((Nat.le_floor_iff (by positivity : 0≤4*M)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).2)
  have card : (S.card:ℝ)≤4*M := by
    have le : S.card≤⌊4*M⌋₊ := (Finset.card_filter_le ..).trans (by simp)
    exact (by exact_mod_cast le : (S.card:ℝ)≤(⌊4*M⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ (S.card:ℝ)*(C*(H^2/M+M^(63/64:ℝ))) := by simpa using Finset.sum_le_card_nsmul _ _ _ terms
    _ ≤ _ := by rw [mul_assoc (4*M)]; exact mul_le_mul_of_nonneg_right card (by positivity)


private theorem window_mass_from_zero (f : ℝ→ℝ) (hf : Continuous f)
    (hs : ∀ x, x∉Ioo (1:ℝ) 2 → f x=0) :
    (∫ x in (0:ℝ)..2, f x)=∫ x in (1:ℝ)..2, f x := by
  have vanish : (∫ x in (0:ℝ)..1, f x)=0 := by
    have zero := intervalIntegral.integral_congr (μ:=MeasureTheory.volume) (f:=f) (g:=fun _ => (0:ℝ)) (a:=0) (b:=1)
      (by intro x hx; rw [Set.uIcc_of_le zero_le_one] at hx; exact hs x (fun h => (not_lt_of_ge hx.2) h.1))
    simpa using zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 2),vanish,zero_add]

/-- The odd prime factor on the fixed scale has unit limiting mass for
a smooth window of integral one supported inside (1,2). -/
theorem hexagon_odd_window_mass (w : ℝ→ℝ) (hw : ContDiff ℝ 1 w)
    (ws : ∀ x, x∉Ioo (1:ℝ) 2 → w x=0) (mass : ∫ t in (1:ℝ)..2, w t=1) :
    Tendsto (fun M : ℝ => oddWindowSum M w/M) atTop (nhds 1) := by
  obtain ⟨C,D,X,cp,dp,xp,bd⟩ := hexagon_translated_odd_prime_test w hw
    (ws 1 (by simp)) (ws 2 (by simp))
  let K := (C+4*D)*2
  have est : ∀ᶠ M : ℝ in atTop, |oddWindowSum M w/M-1| ≤ K*M^(-(1/64):ℝ) := by
    filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2:ℝ)] with M hx hm
    have mp : 0<M := by linarith
    have h := bd M (2*M) hx (by linarith)
    rw [← oddWindowSum_eq mp w ws,mass,mul_one,show 2*M-M=M by ring] at h
    have sq := hexagon_sqrt_log_le_row_power (b:=2*M) (by linarith)
    have pow : (2*M)^(63/64:ℝ) ≤ 2*M^(63/64:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) mp.le]
      have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (63/64:ℝ)≤1)
      rw [Real.rpow_one] at e
      exact mul_le_mul_of_nonneg_right e (by positivity)
    have cap : |oddWindowSum M w-M| ≤ K*M^(63/64:ℝ) := by
      apply h.trans
      dsimp [K]
      linarith [mul_le_mul_of_nonneg_left sq dp.le,mul_le_mul_of_nonneg_left pow (by positivity : 0≤C+4*D)]
    rw [show oddWindowSum M w/M-1=(oddWindowSum M w-M)/M by field_simp,
      abs_div,abs_of_pos mp,show -(1/64:ℝ)=63/64-1 by norm_num,Real.rpow_sub mp,Real.rpow_one]
    exact (div_le_div_of_nonneg_right cap mp.le).trans_eq (by ring)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall (fun M => abs_nonneg _)) est
  simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/64)).const_mul K

/-- Normalized even-row average at H=z^u and M=z^(u+1). The Buchstab
oscillation has the sign of ω(u)−ω(u+1). -/
theorem hexagon_sieve_total_limit {u : ℝ} (hu : 63<u) (w v : ℝ→ℝ) (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    (ws : ∀ x, x∉Ioo (1:ℝ) 2 → w x=0) (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0)
    (wmass : ∫ y in (1:ℝ)..2, w y=1) (vmass : ∫ y in (1:ℝ)..2, v y=1)
    {W D : ℝ} (wp : 0<W) (dp : 0<D) (cap : ∀ x, |w x|≤W) (lip : ∀ x y, |w x-w y| ≤ D*|x-y|) :
    Tendsto (fun z : ℝ => hexagonSieveTotal (z^(u+1)) (z^u) z w v * Real.log z/(z^(u+1)*z^u))
      atTop (nhds (buchstab u-buchstab (u+1))) := by
  let H := fun z : ℝ => z^u
  let M := fun z : ℝ => z^(u+1)
  let V := fun z : ℝ => ∑ h ∈ hexagonCoprimeNumbers (2*H z) z, v (h/H z)
  let F := fun z : ℝ => ∑ t ∈ hexagonCoprimeNumbers (4*M z) z, w (t/(2*M z))
  let main := fun z : ℝ => oddWindowSum (M z) w*V z-H z/2*F z
  have hV : Tendsto (fun z => V z*Real.log z/H z) atTop (nhds (buchstab u)) := by
    simpa [V,H,window_mass_from_zero v hv.continuous vs,vmass] using
      hexagon_weighted_primorial_limit (u:=u) (c:=1) (T:=2) (by linarith) (by norm_num) (by norm_num) v hv (vs 2 (by simp))
  have hF : Tendsto (fun z => F z*Real.log z/M z) atTop (nhds (2*buchstab (u+1))) := by
    have e := hexagon_weighted_primorial_limit (u:=u+1) (c:=2) (T:=2) (by linarith) (by norm_num) (by norm_num) w hw (ws 2 (by simp))
    simpa only [F,M,window_mass_from_zero w hw.continuous ws,wmass,mul_one,
      show ∀ x : ℝ, 2*(2*x)=4*x by intro x; ring] using e
  have hm : Tendsto (fun z => oddWindowSum (M z) w/M z) atTop (nhds 1) :=
    (hexagon_odd_window_mass w hw ws wmass).comp (tendsto_rpow_atTop (by linarith))
  have posM {z : ℝ} (zp : 0<z) : 0<M z := Real.rpow_pos_of_pos zp _
  have posH {z : ℝ} (zp : 0<z) : 0<H z := Real.rpow_pos_of_pos zp _
  have hm0 : Tendsto (fun z => main z*Real.log z/(M z*H z)) atTop (nhds (buchstab u-buchstab (u+1))) := by
    have hh := (hm.mul hV).sub (hF.div_const 2)
    have r : 1*buchstab u-2*buchstab (u+1)/2=buchstab u-buchstab (u+1) := by ring
    rw [r] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    dsimp only [Function.comp_def,main]
    field_simp [(posM hz).ne',(posH hz).ne']
  obtain ⟨C,H₀,cp,hp,rows⟩ := hexagon_primorial_row_sum_error w v hv ws vs vmass wp dp cap lip
  let δ := u-(u+1)*(63/64)
  have δp : 0<δ := by dsimp [δ]; linarith
  let E := fun z : ℝ => (hexagonSieveTotal (M z) (H z) z w v - main z)*Real.log z/(M z*H z)
  have small : Tendsto E atTop (nhds 0) := by
    apply squeeze_zero_norm' (a:=fun z : ℝ => 4*C*(Real.log z/z+Real.log z/z^δ))
    · filter_upwards [(tendsto_rpow_atTop (by linarith : 0<u)).eventually_ge_atTop H₀,
          eventually_ge_atTop (2:ℝ)] with z hh hz
      have zp : 0<z := by linarith
      have hmz : M z=H z*z := Real.rpow_add_one zp.ne' _
      have two : 2*H z≤M z := by rw [hmz,mul_comm]; gcongr
      have h := rows (H z) (M z) z hh two hz
      have lpos := Real.log_nonneg (by linarith : 1≤z)
      have ph := posH zp
      have pm := posM zp
      have id : (M z)^(63/64:ℝ)/(H z)=1/z^δ := by
        dsimp only [M,H,δ]
        rw [← Real.rpow_mul zp.le,Real.rpow_sub zp]
        field_simp [(Real.rpow_pos_of_pos zp u).ne',(Real.rpow_pos_of_pos zp ((u+1)*(63/64))).ne']
      dsimp only [E]
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg lpos,abs_of_pos (mul_pos pm ph)]
      calc
        _ ≤ (4*M z*C*(H z^2/M z+M z^(63/64:ℝ)))*Real.log z/(M z*H z) := by gcongr
        _ = 4*C*(Real.log z/z+Real.log z/z^δ) := by
          have e : H z/M z = 1/z := by rw [hmz]; field_simp
          calc
            _ = 4*C*(Real.log z*(H z/M z)+Real.log z*(M z^(63/64:ℝ)/H z)) := by field_simp
            _ = _ := by rw [e,id]; ring
    · have l1 : Tendsto (fun z : ℝ => Real.log z/z) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (r:=1) one_pos).tendsto_div_nhds_zero
      simpa using (l1.add (isLittleO_log_rpow_atTop δp).tendsto_div_nhds_zero).const_mul (4*C)
  have sum := hm0.add small
  rw [add_zero] at sum
  apply sum.congr (fun z => ?_)
  dsimp only [E,H,M]
  ring

end BandCollapse
