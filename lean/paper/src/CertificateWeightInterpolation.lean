import CertificateWeightTableOrbit
import CertificateRoundedEnergy

/-! # Signed integer interpolation of the Section 7 weight table -/
set_option autoImplicit false
namespace BandCollapse

/-- Floor interpolation between adjacent lower samples and ceiling extrapolation
from the preceding lower sample to the current upper sample. All values are in
units of 1/S, so the endpoint rounding preserves the certified direction. -/
def roundedWeightChord (left right z : ℤ) (a b : ℤ) : ℤ :=
  a+(z-left)*(b-a)/(right-left)

def roundedWeightTangent (prev left z : ℤ) (l u : ℤ) : ℤ :=
  u-((-(z-left)*(u-l))/(left-prev))

private theorem weight_floor_le (n d : ℤ) (hd : 0<d) : ((n/d:ℤ):ℝ)≤(n:ℝ)/d :=
  (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast Int.ediv_mul_le n hd.ne')

private theorem roundedWeightChord_le {a b z L R : ℤ} (ab : a<b) :
    (roundedWeightChord a b z L R : ℝ) ≤
      ((b:ℝ)-z)/(b-a)*L+((z:ℝ)-a)/(b-a)*R := by
  have den : (0:ℝ)<b-a := sub_pos.mpr (by exact_mod_cast ab)
  have h := weight_floor_le ((z-a)*(R-L)) (b-a) (sub_pos.mpr ab)
  dsimp [roundedWeightChord]
  push_cast at h ⊢
  apply (add_le_add_right h (L:ℝ)).trans_eq
  field_simp
  ring

private theorem roundedWeightTangent_ge {c a z L U : ℤ} (ca : c<a) :
    (U:ℝ)+((z:ℝ)-a)*((U-L)/(a-c)) ≤ (roundedWeightTangent c a z L U:ℝ) := by
  have h := weight_floor_le (-(z-a)*(U-L)) (a-c) (sub_pos.mpr ca)
  dsimp [roundedWeightTangent]
  push_cast at h ⊢
  linarith only [h,show -((z:ℝ)-a)*((U:ℝ)-L)/(a-c) = -(((z:ℝ)-a)*((U-L)/(a-c))) by ring]

/-- The real weight on rounded physical coordinates is enclosed by the integer
interpolation used in WeightTable.cells, including queries at either endpoint. -/
theorem rounded_weight_interpolant {W : ℝ → ℝ} (hcw : ConcaveOn ℝ (Set.Ioi 0) W)
    {S c a b z L A B U : ℤ} (hs : 0<S) (hc : 0<c) (ca : c<a) (ab : a<b) (hz : a≤z ∧ z≤b)
    (wl : (L:ℝ)/S ≤ W ((c:ℝ)/S)) (wa : (A:ℝ)/S ≤ W ((a:ℝ)/S))
    (wb : (B:ℝ)/S ≤ W ((b:ℝ)/S)) (wu : W ((a:ℝ)/S) ≤ (U:ℝ)/S) :
    W ((z:ℝ)/S) ∈ Set.Icc ((roundedWeightChord a b z A B:ℝ)/S) ((roundedWeightTangent c a z L U:ℝ)/S) := by
  have s : (0:ℝ)<S := by exact_mod_cast hs
  have da : (0:ℝ)<a-c := sub_pos.mpr (by exact_mod_cast ca)
  have db : (0:ℝ)<b-a := sub_pos.mpr (by exact_mod_cast ab)
  have cov := secant_enclosure_of_concave (x:=(z:ℝ)/S) hcw (div_pos (by exact_mod_cast hc) s)
    ((div_lt_div_iff_of_pos_right s).mpr (by exact_mod_cast ca))
    ((div_lt_div_iff_of_pos_right s).mpr (by exact_mod_cast ab))
    (Set.mem_Icc.mpr ⟨(div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hz.1),
      (div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hz.2)⟩) wl wa wb wu
  have low := div_le_div_of_nonneg_right (roundedWeightChord_le (z:=z) (L:=A) (R:=B) ab) s.le
  have high := div_le_div_of_nonneg_right (roundedWeightTangent_ge (z:=z) (L:=L) (U:=U) ca) s.le
  refine ⟨low.trans (le_of_eq_of_le ?_ cov.1),cov.2.trans (le_of_eq_of_le ?_ high)⟩
  all_goals simp only [←sub_div,div_div_div_cancel_right₀ s.ne']; ring

private theorem concave_geometricWeight {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ConcaveOn ℝ (Set.Ioi 0) (geometricWeight p q) := by
  have ep : 2*(p/2)=p := by ring
  have eq : 2*(q/2)=q := by ring
  apply (concaveOn_certificate_weight (α:=p/2) (β:=q/2) (by rwa [ep]) (by rwa [eq])).congr
  intro x hx
  simpa only [ep,eq] using (geometricWeight_eq_certificate (α:=p/2) (β:=q/2) hx).symm

/-- Emit the two directed endpoints from any three certified, ordered table
nodes. The previous upper and the following upper are unused by the algorithm. -/
theorem rounded_archive_weight {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    {S c a b z : ℕ} {prev curr next : WeightKnotBand} (hs : 0<S)
    (hc : 0<c) (ca : c<a) (ab : a<b) (hz : a≤z ∧ z≤b)
    (ls : prev.Covers S (geometricWeight p q ((c:ℝ)/S)))
    (ms : curr.Covers S (geometricWeight p q ((a:ℝ)/S)))
    (rs : next.Covers S (geometricWeight p q ((b:ℝ)/S))) :
    geometricWeight p q ((z:ℝ)/S) ∈ Set.Icc
      ((roundedWeightChord a b z curr.lo next.lo:ℝ)/S) ((roundedWeightTangent c a z prev.lo curr.hi:ℝ)/S) := by
  have checked := rounded_weight_interpolant (S:=(S:ℤ)) (c:=(c:ℤ)) (a:=(a:ℤ)) (b:=(b:ℤ)) (z:=(z:ℤ))
    (L:=(prev.lo:ℤ)) (A:=(curr.lo:ℤ)) (B:=(next.lo:ℤ)) (U:=(curr.hi:ℤ))
    (concave_geometricWeight hp hq) (by exact_mod_cast hs) (by exact_mod_cast hc)
    (by exact_mod_cast ca) (by exact_mod_cast ab) (by exact_mod_cast hz)
    (by simpa only [Int.cast_natCast] using ls.1) (by simpa only [Int.cast_natCast] using ms.1)
    (by simpa only [Int.cast_natCast] using rs.1) (by simpa only [Int.cast_natCast] using ms.2)
  simpa only [Int.cast_natCast] using checked

/-- The two affine bounds used throughout a physical subcell. Concavity
extends the lower endpoint bounds. The upper bound uses the same preceding
secant on the entire subcell, including irrational interior coordinates. -/
theorem rounded_weight_subcell {W : ℝ → ℝ} (hw : ConcaveOn ℝ (Set.Ioi 0) W)
    {S c a b u v L A B U : ℤ} (hs : 0<S) (hc : 0<c) (ca : c<a) (ab : a<b)
    (hu : a≤u ∧ u≤b) (hv : a≤v ∧ v≤b)
    (wl : (L:ℝ)/S ≤ W ((c:ℝ)/S)) (wa : (A:ℝ)/S ≤ W ((a:ℝ)/S))
    (wb : (B:ℝ)/S ≤ W ((b:ℝ)/S)) (wu : W ((a:ℝ)/S) ≤ (U:ℝ)/S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let low := fun z => (roundedWeightChord a b z A B:ℝ)/S
    let high := fun z => (roundedWeightTangent c a z L U:ℝ)/S
    W (cellChord ((u:ℝ)/S) ((v:ℝ)/S) t) ∈
      Set.Icc (cellChord (low u) (low v) t) (cellChord (high u) (high v) t) := by
  dsimp only
  have s : (0:ℝ)<S := by exact_mod_cast hs
  have apos : 0<a := hc.trans ca
  have Upos : 0<(u:ℝ)/S := div_pos (by exact_mod_cast apos.trans_le hu.1) s
  have Vpos : 0<(v:ℝ)/S := div_pos (by exact_mod_cast apos.trans_le hv.1) s
  have t0 := sub_nonneg.mpr ht.2
  have affine_mono {p q P Q : ℝ} (l : p≤P) (r : q≤Q) :
      cellChord p q t ≤ cellChord P Q t := add_le_add
    (mul_le_mul_of_nonneg_left l t0) (mul_le_mul_of_nonneg_left r ht.1)
  have diag (z : ℝ) : cellChord z z t=z := by dsimp [cellChord]; ring
  have inside : cellChord ((u:ℝ)/S) ((v:ℝ)/S) t ∈ Set.Icc ((a:ℝ)/S) ((b:ℝ)/S) := by
    constructor
    · rw [←diag ((a:ℝ)/S)]
      exact affine_mono ((div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hu.1))
        ((div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hv.1))
    · rw [←diag ((b:ℝ)/S)]
      exact affine_mono ((div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hu.2))
        ((div_le_div_iff_of_pos_right s).mpr (by exact_mod_cast hv.2))
  have eu := rounded_weight_interpolant hw hs hc ca ab hu wl wa wb wu
  have ev := rounded_weight_interpolant hw hs hc ca ab hv wl wa wb wu
  constructor
  · apply (affine_mono eu.1 ev.1).trans
    simpa only [cellChord,smul_eq_mul] using hw.2 Upos Vpos t0 ht.1 (by ring : 1-t+t=1)
  · have cov := secant_enclosure_of_concave hw (div_pos (by exact_mod_cast hc) s)
      ((div_lt_div_iff_of_pos_right s).mpr (by exact_mod_cast ca))
      ((div_lt_div_iff_of_pos_right s).mpr (by exact_mod_cast ab)) inside wl wa wb wu
    let line := fun (z : ℝ) => (U+(z-a)*(((U:ℝ)-L)/(a-c)))/S
    have endpoint (z : ℤ) : line z ≤ (roundedWeightTangent c a z L U:ℝ)/S :=
      div_le_div_of_nonneg_right (roundedWeightTangent_ge ca) s.le
    apply cov.2.trans (le_of_eq_of_le _ (affine_mono (endpoint u) (endpoint v)))
    dsimp only [line,cellChord]
    simp only [←sub_div,div_div_div_cancel_right₀ s.ne']
    ring

/-- Compare a proposed physical coordinate and both weights against the
specified orbit of the exact archived initial interval. -/
def archivedWeightNodeCheck (base : WeightKnotBand) (i x lo hi : ℕ) : Bool :=
  let u := weightStateAt (2^96) (windowWeightStart (2^96) base) (windowWeightStep (2^96) base) i
  let node := u.node (2^96)
  decide (0<u.x.lo ∧ 0<u.a.lo+u.b.lo ∧ u.x.hi=x ∧ node.lo=lo ∧ node.hi=hi)

theorem checked_archive_weight_node {N : ℕ} {base : WeightKnotBand} (orbit : ArchiveWeightNodes N base)
    {i x lo hi : ℕ} (check : archivedWeightNodeCheck base i x lo hi=true) :
    (⟨lo,hi⟩ : WeightKnotBand).Covers (2^96) (geometricWeight (2/Real.log N) (1/4) ((x:ℝ)/(2^96:ℕ))) := by
  let u := weightStateAt (2^96) (windowWeightStart (2^96) base) (windowWeightStep (2^96) base) i
  change decide (0<u.x.lo ∧ 0<u.a.lo+u.b.lo ∧ u.x.hi=x ∧
    (u.node (2^96)).lo=lo ∧ (u.node (2^96)).hi=hi) = true at check
  obtain ⟨hx,hd,ex,el,eh⟩ := of_decide_eq_true check
  subst x lo hi
  exact orbit i hx hd

/-- Apply the pointwise chord on the entire subcell to three stored table
nodes. All remaining parameters are signed integers or scale parameters. -/
theorem archive_weight_subcell {N : ℕ} (hp : 2/Real.log N ∈ Set.Icc 0 1)
    {c a b u v : ℕ} {prev curr next : WeightKnotBand} (hc : 0<c) (ca : c<a) (ab : a<b)
    (hu : a≤u ∧ u≤b) (hv : a≤v ∧ v≤b)
    (ps : prev.Covers (2^96) (geometricWeight (2/Real.log N) (1/4) ((c:ℝ)/(2^96:ℕ))))
    (ms : curr.Covers (2^96) (geometricWeight (2/Real.log N) (1/4) ((a:ℝ)/(2^96:ℕ))))
    (ns : next.Covers (2^96) (geometricWeight (2/Real.log N) (1/4) ((b:ℝ)/(2^96:ℕ))))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let S : ℝ := ((2^96:ℕ):ℝ)
    let w := geometricWeight (2/Real.log N) (1/4) (cellChord ((u:ℝ)/S) ((v:ℝ)/S) t)
    let low := fun z => (roundedWeightChord a b z curr.lo next.lo:ℝ)/S
    let high := fun z => (roundedWeightTangent c a z prev.lo curr.hi:ℝ)/S
    w ∈ Set.Icc (cellChord (low u) (low v) t) (cellChord (high u) (high v) t) := by
  have H := rounded_weight_subcell (S:=((2^96:ℕ):ℤ)) (c:=(c:ℤ)) (a:=(a:ℤ)) (b:=(b:ℤ)) (u:=(u:ℤ)) (v:=(v:ℤ))
    (L:=(prev.lo:ℤ)) (A:=(curr.lo:ℤ)) (B:=(next.lo:ℤ)) (U:=(curr.hi:ℤ))
    (concave_geometricWeight hp (q:=1/4) (by constructor <;> norm_num)) (by decide) (by exact_mod_cast hc)
    (by exact_mod_cast ca) (by exact_mod_cast ab) (by exact_mod_cast hu) (by exact_mod_cast hv)
    (by simpa only [Int.cast_natCast] using ps.1) (by simpa only [Int.cast_natCast] using ms.1)
    (by simpa only [Int.cast_natCast] using ns.1) (by simpa only [Int.cast_natCast] using ms.2) ht
  simpa only [Int.cast_natCast] using H

end BandCollapse
