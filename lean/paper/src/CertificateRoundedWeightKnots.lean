import CertificateWeightChords
import Mathlib.Algebra.Order.Floor.Div

/-! # Outward rounding at Section 7 geometric weight knots -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- Reciprocal-power representation used by the archive's weight table. -/
def geometricWeight (p q x : ℝ) : ℝ := 1/(x^(-p)+x^(-q))

theorem geometricWeight_eq_certificate {α β x : ℝ} (hx : 0<x) :
    geometricWeight (2*α) (2*β) x = x^(2*α)/(1+x^(-2*(β-α))) := by
  rw [show -2*(β-α) = 2*α-2*β by ring, Real.rpow_sub hx]
  dsimp [geometricWeight]
  rw [Real.rpow_neg hx.le,Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos hx (2*α)).ne', (Real.rpow_pos_of_pos hx (2*β)).ne']

theorem geometricWeight_mono {p q : ℝ} (hp : 0≤p) (hq : 0≤q) :
    MonotoneOn (geometricWeight p q) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact one_div_le_one_div_of_le
    (add_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hy _))
    (add_le_add (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hp))
      (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hq)))

/-- W(x)/x decreases because its reciprocal is the sum of the two
positive powers with exponents 1-p and 1-q. -/
theorem geometricWeight_ratio_anti {p q : ℝ} (hp : p≤1) (hq : q≤1) :
    AntitoneOn (fun x => geometricWeight p q x/x) (Set.Ioi 0) := by
  have form (x : ℝ) (hx : 0<x) :
      geometricWeight p q x/x = 1/(x^(1-p)+x^(1-q)) := by
    rw [sub_eq_add_neg,sub_eq_add_neg,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    simp only [geometricWeight,div_div,add_mul,mul_comm x]
  intro x hx y hy hxy
  change geometricWeight p q y/y ≤ geometricWeight p q x/x
  rw [form x hx,form y hy]
  exact one_div_le_one_div_of_le
    (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _))
    (add_le_add (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hp))
      (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hq)))

/-- The exact knot t lies between the stored bounds a and b. The archive
uses b as the physical node, retains the lower weight and corrects the
upper one by b/a. This applies also when a=b or t is an endpoint. -/
theorem geometricWeight_rounded_node {p q a t b L U : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (ha : 0<a)
    (h : t ∈ Set.Icc a b) (weights : geometricWeight p q t ∈ Set.Icc L U) :
    geometricWeight p q b ∈ Set.Icc L (U*b/a) := by
  have ht := ha.trans_le h.1
  have hb := ht.trans_le h.2
  have wt : 0<geometricWeight p q t :=
    one_div_pos.mpr (add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _))
  have hU := wt.trans_le weights.2
  refine ⟨weights.1.trans (geometricWeight_mono hp.1 hq.1 ht hb h.2), ?_⟩
  have scaled := geometricWeight_ratio_anti hp.2 hq.2 ht hb h.2
  change geometricWeight p q b/b ≤ geometricWeight p q t/t at scaled
  have ratio : geometricWeight p q t/t ≤ U/a :=
    div_le_div₀ hU.le weights.2 ha h.1
  have upper := (div_le_iff₀ hb).mp (scaled.trans ratio)
  exact upper.trans_eq (by ring)

/-- Cross multiplication checks an outward upper rounding in fixed-point
coordinates, with the same integers as ceil(w.hi*x.hi/x.lo). -/
theorem geometricWeight_fixed_node {p q t : ℝ} {S A B L U C : ℕ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hS : 0<S) (hA : 0<A)
    (knot : t ∈ Set.Icc ((A:ℝ)/S) ((B:ℝ)/S))
    (weight : geometricWeight p q t ∈ Set.Icc ((L:ℝ)/S) ((U:ℝ)/S))
    (ceilBound : U*B ≤ C*A) :
    geometricWeight p q ((B:ℝ)/S) ∈ Set.Icc ((L:ℝ)/S) ((C:ℝ)/S) := by
  have s : (0:ℝ)<S := by exact_mod_cast hS
  have a : (0:ℝ)<A := by exact_mod_cast hA
  have raw := geometricWeight_rounded_node hp hq (div_pos a s) knot weight
  refine ⟨raw.1,raw.2.trans ?_⟩
  calc
    _ = ((U:ℝ)*B/A)/S := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ a).mpr (by exact_mod_cast ceilBound)) s.le

/-- Exact recurrence underlying the three outward-rounded interval products.
The reciprocal-power values always correspond to the same real geometric knot. -/
theorem weight_geometric_orbit {p q x r : ℝ} (hx : 0<x) (hr : 0<r) (k : ℕ) :
    let t := x*r^k
    t^(-p) = x^(-p)*(r^(-p))^k ∧ t^(-q) = x^(-q)*(r^(-q))^k := by
  have eval (e : ℝ) : (x*r^k)^e=x^e*(r^e)^k := by
    rw [Real.mul_rpow hx.le (pow_nonneg hr.le k),← Real.rpow_natCast_mul hr.le,
      mul_comm (k:ℝ) e,Real.rpow_mul_natCast hr.le]
  exact ⟨eval _,eval _⟩


/-- Nonnegative fixed-point intervals in units of 1/S. -/
structure WeightKnotBand where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

namespace WeightKnotBand

def Covers (v : WeightKnotBand) (S : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Icc ((v.lo:ℝ)/S) ((v.hi:ℝ)/S)

def add (a b : WeightKnotBand) : WeightKnotBand := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mul (S : ℕ) (a b : WeightKnotBand) : WeightKnotBand :=
  ⟨a.lo*b.lo/S,(a.hi*b.hi) ⌈/⌉ S⟩
def recip (S : ℕ) (a : WeightKnotBand) : WeightKnotBand :=
  ⟨S^2/a.hi,(S^2) ⌈/⌉ a.lo⟩
def sqrt (S : ℕ) (a : WeightKnotBand) : WeightKnotBand :=
  ⟨(a.lo*S).sqrt,(a.hi*S).sqrt+1⟩

end WeightKnotBand
open WeightKnotBand

private theorem div_down (v d : ℕ) (hd : 0<d) : ((v/d:ℕ):ℝ) ≤ (v:ℝ)/d :=
  (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast Nat.div_mul_le_self v d)

private theorem div_up (v d : ℕ) (hd : 0<d) : (v:ℝ)/d ≤ ((v ⌈/⌉ d:ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
  have h : v≤d*(v ⌈/⌉ d) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  exact_mod_cast (by simpa only [Nat.mul_comm d] using h : v≤(v ⌈/⌉ d)*d)

theorem weightKnotBand_covers_add {a b : WeightKnotBand} {x y : ℝ} {S : ℕ}
    (ha : a.Covers S x) (hb : b.Covers S y) : (a.add b).Covers S (x+y) := by
  simpa only [Covers,Set.mem_Icc,add,Nat.cast_add,add_div] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem weightKnotBand_covers_mul {a b : WeightKnotBand} {x y : ℝ} {S : ℕ} (hs : 0<S)
    (ha : a.Covers S x) (hb : b.Covers S y) : (mul S a b).Covers S (x*y) := by
  have s : (0:ℝ)<S := by exact_mod_cast hs
  have ny : 0≤y := (show 0≤(b.lo:ℝ)/S by positivity).trans hb.1
  have nx : 0≤x := (show 0≤(a.lo:ℝ)/S by positivity).trans ha.1
  change _ ∈ Set.Icc (((a.lo*b.lo/S:ℕ):ℝ)/S) ((((a.hi*b.hi) ⌈/⌉ S:ℕ):ℝ)/S)
  constructor
  · apply (div_le_div_of_nonneg_right (div_down (a.lo*b.lo) S hs) s.le).trans
    rw [Nat.cast_mul,div_div,← div_mul_div_comm]
    exact mul_le_mul ha.1 hb.1 (by positivity) nx
  · apply le_trans _ (div_le_div_of_nonneg_right (div_up (a.hi*b.hi) S hs) s.le)
    rw [Nat.cast_mul,div_div,← div_mul_div_comm]
    exact mul_le_mul ha.2 hb.2 ny (by positivity)

theorem weightKnotBand_covers_recip {a : WeightKnotBand} {x : ℝ} {S : ℕ} (hs : 0<S)
    (hlo : 0<a.lo) (h : a.Covers S x) : (recip S a).Covers S (1/x) := by
  have s : (0:ℝ)<S := by exact_mod_cast hs
  have l : (0:ℝ)<a.lo := by exact_mod_cast hlo
  have x0 := (div_pos l s).trans_le h.1
  have u : (0:ℝ)<a.hi := (mul_pos x0 s).trans_le ((le_div_iff₀ s).mp h.2)
  have hu : 0<a.hi := by exact_mod_cast u
  change _ ∈ Set.Icc (((S^2/a.hi:ℕ):ℝ)/S) ((((S^2) ⌈/⌉ a.lo:ℕ):ℝ)/S)
  constructor
  · apply (div_le_div_of_nonneg_right (div_down (S^2) a.hi hu) s.le).trans
    calc
      _ = 1/((a.hi:ℝ)/S) := by push_cast; field_simp
      _ ≤ _ := one_div_le_one_div_of_le x0 h.2
  · apply le_trans _ (div_le_div_of_nonneg_right (div_up (S^2) a.lo hlo) s.le)
    calc
      _ ≤ 1/((a.lo:ℝ)/S) := one_div_le_one_div_of_le (div_pos l s) h.1
      _ = _ := by push_cast; field_simp

theorem weightKnotBand_covers_sqrt {a : WeightKnotBand} {x : ℝ} {S : ℕ} (hs : 0<S)
    (h : a.Covers S x) : (sqrt S a).Covers S (Real.sqrt x) := by
  have s : (0:ℝ)<S := by exact_mod_cast hs
  have x0 : 0≤x := (show 0≤(a.lo:ℝ)/S by positivity).trans h.1
  have eval : (Real.sqrt x*S)^2=x*(S:ℝ)^2 := by rw [mul_pow,Real.sq_sqrt x0]
  have lo := mul_le_mul_of_nonneg_right ((div_le_iff₀ s).mp h.1) s.le
  have hi := mul_le_mul_of_nonneg_right ((le_div_iff₀ s).mp h.2) s.le
  have L : (((a.lo*S).sqrt:ℕ):ℝ)^2 ≤ (a.lo:ℝ)*S := by exact_mod_cast Nat.sqrt_le' (a.lo*S)
  have U : (a.hi:ℝ)*S ≤ ((((a.hi*S).sqrt+1:ℕ):ℝ))^2 := by exact_mod_cast (Nat.lt_succ_sqrt' (a.hi*S)).le
  change _ ∈ Set.Icc (((a.lo*S).sqrt:ℝ)/S) ((((a.hi*S).sqrt+1:ℕ):ℝ)/S)
  constructor
  · apply (div_le_iff₀ s).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [eval]
    nlinarith only [lo,L]
  · apply (le_div_iff₀ s).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [eval]
    nlinarith only [hi,U]

/-- The three bands stored by the verifier before it emits one rounded node. -/
structure WeightKnotState where
  x : WeightKnotBand
  a : WeightKnotBand
  b : WeightKnotBand

namespace WeightKnotState

def Covers (u : WeightKnotState) (S : ℕ) (p q t : ℝ) : Prop :=
  u.x.Covers S t ∧ u.a.Covers S (t^(-p)) ∧ u.b.Covers S (t^(-q))

def advance (S : ℕ) (u step : WeightKnotState) : WeightKnotState :=
  ⟨.mul S u.x step.x,.mul S u.a step.a,.mul S u.b step.b⟩

end WeightKnotState
open WeightKnotState

theorem weightKnotState_covers_advance {u step : WeightKnotState} {p q t r : ℝ} {S : ℕ} (hs : 0<S)
    (ht : 0<t) (hr : 0<r) (hu : u.Covers S p q t) (hstep : step.Covers S p q r) :
    (advance S u step).Covers S p q (t*r) := by
  refine ⟨weightKnotBand_covers_mul hs hu.1 hstep.1,?_,?_⟩ <;> rw [Real.mul_rpow ht.le hr.le]
  · exact weightKnotBand_covers_mul hs hu.2.1 hstep.2.1
  · exact weightKnotBand_covers_mul hs hu.2.2 hstep.2.2

namespace WeightKnotState

def node (u : WeightKnotState) (S : ℕ) : WeightKnotBand :=
  let w := WeightKnotBand.recip S (u.a.add u.b)
  ⟨w.lo,(w.hi*u.x.hi) ⌈/⌉ u.x.lo⟩

end WeightKnotState

theorem weightKnotState_covers_node {u : WeightKnotState} {p q t : ℝ} {S : ℕ} (hs : 0<S)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hu : u.Covers S p q t)
    (hx : 0<u.x.lo) (hd : 0<u.a.lo+u.b.lo) :
    (u.node S).Covers S (geometricWeight p q ((u.x.hi:ℝ)/S)) := by
  let w := WeightKnotBand.recip S (u.a.add u.b)
  have weight : w.Covers S (geometricWeight p q t) :=
    weightKnotBand_covers_recip hs hd (weightKnotBand_covers_add hu.2.1 hu.2.2)
  apply geometricWeight_fixed_node hp hq hs hx hu.1 weight
  change w.hi*u.x.hi ≤ ((w.hi*u.x.hi) ⌈/⌉ u.x.lo)*u.x.lo
  rw [Nat.mul_comm _ u.x.lo]
  exact (ceilDiv_le_iff_le_mul hx).mp le_rfl

end BandCollapse
