import Mathlib

/-! # The Buchstab function and its positive one-step differences -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace BandCollapse

/-- Successive integrations of the delay equation. Each iteration extends
the exact solution by one more unit interval. The clamped endpoints keep
the auxiliary functions continuous on the whole real line. -/
private def buchstabIter : ℕ → ℝ → ℝ
  | 0, u => 1/max 1 u
  | n+1, u => (1+∫ s in (2:ℝ)..max 2 u, buchstabIter n (s-1))/(max 1 u)

private theorem buchstabIter_continuous (n : ℕ) : Continuous (buchstabIter n) := by
  have den : ∀ x : ℝ, max 1 x ≠ 0 := fun x => (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)).ne'
  induction n with
  | zero => exact continuous_const.div (continuous_const.max continuous_id) den
  | succ n ih =>
    have cont := ih.comp (continuous_id.sub (continuous_const (y:=(1:ℝ))))
    have prim : Continuous (fun v : ℝ => ∫ s in (2:ℝ)..v, buchstabIter n (s-1)) :=
      (intervalIntegral.differentiable_integral_of_continuous cont).continuous
    exact (continuous_const.add (prim.comp (continuous_const.max continuous_id))).div
      (continuous_const.max continuous_id) den

private theorem buchstabIter_stable (n : ℕ) {u : ℝ} (hu : u≤(n:ℝ)+2) :
    buchstabIter (n+1) u = buchstabIter n u := by
  induction n generalizing u with
  | zero =>
    have h : u≤2 := by simpa using hu
    simp [buchstabIter,max_eq_left h]
  | succ n ih =>
    change (1+(∫ s in (2:ℝ)..max 2 u, buchstabIter (n+1) (s-1)))/max 1 u =
      (1+(∫ s in (2:ℝ)..max 2 u, buchstabIter n (s-1)))/max 1 u
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (le_max_left _ _)] at hs
    apply ih
    have h := hs.2
    push_cast at hu
    rcases max_cases (2:ℝ) u with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at h <;> linarith only [h,hu,(Nat.cast_nonneg n : (0:ℝ)≤n)]

private theorem buchstabIter_agree {m n : ℕ} (hm : n ≤ m) {u : ℝ} (hu : u≤(n:ℝ)+2) :
    buchstabIter m u = buchstabIter n u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (buchstabIter_stable (n+k) (by push_cast; linarith only [hu,(Nat.cast_nonneg k : (0:ℝ)≤k)])).trans ih

/-- The Buchstab function, with the usual zero extension below one. -/
def buchstab (u : ℝ) : ℝ := if 1≤u then buchstabIter ⌈u⌉₊ u else 0

private theorem buchstab_eq_iter {n : ℕ} {u : ℝ} (hu : 1≤u) (hi : u≤(n:ℝ)+2) :
    buchstab u = buchstabIter n u := by
  rw [buchstab,ite_eq_left hu]
  rcases le_total n ⌈u⌉₊ with h|h
  · exact buchstabIter_agree h hi
  · exact (buchstabIter_agree h (by linarith only [Nat.le_ceil u])).symm

theorem buchstab_initial {u : ℝ} (hu : u ∈ Icc (1:ℝ) 2) : buchstab u = 1/u := by
  rw [buchstab_eq_iter (n:=0) hu.1 (by simpa using hu.2)]
  simp [buchstabIter,max_eq_right hu.1]

/-- Integral form of the delay equation, valid starting at the first junction. -/
theorem buchstab_integral_eq {u : ℝ} (hu : 2 ≤ u) :
    u * buchstab u = 1 + ∫ t in (2:ℝ)..u, buchstab (t-1) := by
  let n := ⌈u⌉₊
  have hn : u ≤ (n:ℝ) := Nat.le_ceil u
  have hu1 : 1≤u := by linarith
  rw [buchstab_eq_iter (n:=n+1) hu1 (by push_cast; linarith)]
  simp only [buchstabIter,max_eq_right hu,max_eq_right hu1]
  have eu : u ≠ 0 := by linarith
  field_simp
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hu] at ht
  exact (buchstab_eq_iter (by linarith [ht.1]) (by linarith [ht.2])).symm

/-- Initial data on [1,2] and the integrated delay equation uniquely determine
the function on [1,∞), independently of its extension to negative arguments. -/
theorem buchstab_eq_of_integral_equation (w : ℝ → ℝ)
    (hinit : ∀ u ∈ Icc (1:ℝ) 2, w u = 1/u)
    (hstep : ∀ u : ℝ, 2≤u → u * w u = 1 + ∫ t in (2:ℝ)..u, w (t-1)) :
    ∀ u : ℝ, 1≤u → buchstab u = w u := by
  have interval (n : ℕ) : ∀ u : ℝ, 1≤u → u≤(n:ℝ)+2 → buchstab u = w u := by
    induction n with
    | zero =>
      intro u hu hub
      have hm : u ∈ Icc (1:ℝ) 2 := ⟨hu, by simpa using hub⟩
      exact (buchstab_initial hm).trans (hinit u hm).symm
    | succ n ih =>
      intro u hu hub
      by_cases h : u≤2
      · exact (buchstab_initial ⟨hu,h⟩).trans (hinit u ⟨hu,h⟩).symm
      have h2 : 2≤u := (lt_of_not_ge h).le
      apply mul_left_cancel₀ (show u ≠ 0 by linarith)
      rw [buchstab_integral_eq h2,hstep u h2]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h2] at ht
      exact ih (t-1) (by linarith [ht.1]) (by push_cast at hub; linarith [ht.2])
  exact fun u hu => interval ⌈u⌉₊ u hu (by linarith [Nat.le_ceil u])

theorem buchstab_hasDerivAt {u : ℝ} (hu : 2<u) :
    HasDerivAt buchstab ((buchstab (u-1)-buchstab u)/u) u := by
  let n := ⌈u⌉₊
  let A := fun y : ℝ => 1 + ∫ s in (2:ℝ)..y, buchstabIter n (s-1)
  have leN : u≤(n:ℝ) := Nat.le_ceil _
  have h0 : u≠0 := by linarith
  have prev := buchstab_eq_iter (n:=n) (u:=u-1) (by linarith) (by linarith)
  have near : buchstab =ᶠ[𝓝 u] (fun y => A y/y) := by
    filter_upwards [lt_mem_nhds hu,gt_mem_nhds (show u<(n:ℝ)+2 by linarith)] with y hy hj
    rw [buchstab_eq_iter (n:=n+1) (by linarith) (by push_cast; linarith)]
    simp only [buchstabIter,max_eq_right hy.le,max_eq_right (show 1≤y by linarith),A]
  have cont : Continuous (fun s : ℝ => buchstabIter n (s-1)) :=
    (buchstabIter_continuous n).comp (continuous_id.sub continuous_const)
  have int := intervalIntegral.integral_hasDerivAt_right (a:=(2:ℝ)) (b:=u)
    (cont.intervalIntegrable (μ:=volume) _ _) cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have dA : HasDerivAt A (buchstabIter n (u-1)) u := int.const_add 1
  have d := (dA.div (hasDerivAt_id u) h0).congr_of_eventuallyEq near
  convert d using 1
  rw [prev,near.eq_of_nhds]
  simp only [id_eq,mul_one]
  field_simp

/-- A constant tail is incompatible with the defining initial values:
the delay differential equation extends any constant interval backwards. -/
private theorem buchstab_no_constant_tail (R c : ℝ) :
    ¬ (∀ x : ℝ, R<x → buchstab x=c) := by
  intro tail
  have extend (n : ℕ) : ∀ x : ℝ, 1<x → R-(n:ℝ)<x → buchstab x=c := by
    induction n with
    | zero => intro x _ hx; exact tail x (by simpa using hx)
    | succ n ih =>
      intro x hx hR
      have hnext : R-(n:ℝ) < x+1 := by push_cast at hR; linarith
      have h1 : (1:ℝ) < x+1 := by linarith
      have near : buchstab =ᶠ[𝓝 (x+1)] fun _ => c := by
        filter_upwards [lt_mem_nhds hnext,lt_mem_nhds h1] with y hy hy'
        exact ih y hy' hy
      have d : HasDerivAt buchstab 0 (x+1) := (hasDerivAt_const _ c).congr_of_eventuallyEq near
      have zero := (buchstab_hasDerivAt (u:=x+1) (by linarith)).unique d
      have num := (div_eq_zero_iff.mp zero).resolve_right (by linarith)
      rw [add_sub_cancel_right,near.eq_of_nhds] at num
      exact sub_eq_zero.mp num
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have ha := extend n (3/2) (by norm_num) (by linarith)
  have hb := extend n (7/4) (by norm_num) (by linarith)
  rw [buchstab_initial (by norm_num : (3/2:ℝ) ∈ Icc 1 2)] at ha
  rw [buchstab_initial (by norm_num : (7/4:ℝ) ∈ Icc 1 2)] at hb
  norm_num at ha hb
  linarith

/-- The qualitative Buchstab input to the choice of u in equation (6)
of the Hexagon argument. The lower cutoff is arbitrary. -/
theorem exists_buchstab_gt_shift (A : ℝ) :
    ∃ u : ℝ, A<u ∧ buchstab (u+1)<buchstab u := by
  by_contra! step
  let R := max 3 (A+2)
  have R3 : (3:ℝ)≤R := le_max_left _ _
  have RA : A+2≤R := le_max_right _ _
  have diff : DifferentiableOn ℝ buchstab (Ioi R) :=
    fun x hx => (buchstab_hasDerivAt (show 2<x by change R<x at hx; linarith)).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn buchstab (Ioi R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R) diff.continuousOn
    · rwa [isOpen_Ioi.interior_eq]
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      change R<x at hx
      rw [(buchstab_hasDerivAt (show 2<x by linarith)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      apply sub_nonpos.mpr
      simpa only [sub_add_cancel] using step (x-1) (by linarith)
  have zero : (Ioi (R+1)).EqOn (deriv buchstab) 0 := by
    intro x hx
    change R+1<x at hx
    change deriv buchstab x=0
    rw [(buchstab_hasDerivAt (show 2<x by linarith)).deriv]
    have e : buchstab (x-1)=buchstab x := le_antisymm
      (by simpa only [sub_add_cancel] using step (x-1) (by linarith))
      (anti (show R<x-1 by linarith) (show R<x by linarith) (by linarith))
    rw [e,sub_self,zero_div]
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (diff.mono (Ioi_subset_Ioi (show R≤R+1 by linarith))) zero
  exact buchstab_no_constant_tail (R+1) c hc

/-- Both inequalities required of the auxiliary parameter in Hexagon (6). -/
theorem exists_hexagon_buchstab_parameter (D : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ u : ℝ, 4<u ∧ D+2<d*(u/2-1) ∧ buchstab (u+1)<buchstab u := by
  obtain ⟨u,hu,drop⟩ := exists_buchstab_gt_shift (max 4 (2*((D+2)/d+1)))
  have h := (le_max_right 4 _).trans_lt hu
  have hh : (D+2)/d<u/2-1 := by linarith
  exact ⟨u,(le_max_left ..).trans_lt hu,by simpa only [mul_comm d] using (div_lt_iff₀ hd).mp hh,drop⟩

end BandCollapse
