import Uniform2754OutsideTripleMandatoryPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {j s c : ℕ} {x : ℤ} {p w : Path}

private theorem loadGap {f : FrameOf} {u b : Site} {z : ℤ}
    (hc : c ≤ 7) (a : f.atSite c u (1024+x)) (xl : 0 ≤ x) (xh : x ≤ size c)
    (q : ∃ y : ℕ,2^c ≤ y ∧ y < 2^(c+1) ∧ f.atSite c b y)
    (e : Geometry.same z ((u.val:ℤ)-b.val)) (l : -768 < z) (h : z < 768) : False := by
  obtain ⟨y,yl,yh,q⟩ := q
  have hh : 0 ≤ (y:ℤ) ∧ y ≤ 255 ∧ x ≤ 128 := by
    have yb := Nat.pow_le_pow_right (by decide : 0 < 2) (show c+1 ≤ 8 by omega)
    have xb := size_mono hc
    change size c ≤ 128 at xb
    change 2^(c+1) ≤ 256 at yb
    omega
  cases r : f.reverse <;>
    simp only [FrameOf.atSite,orient,r,Bool.false_eq_true,if_false,if_true,Geometry.same] at a q e <;>
    omega


private theorem atStart {b : Bool} (start : Release (unitTape p) w j () b)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape p) (j+1) 8 x ()) : False := by
  let f := FrameOf.mk (Sibling w j) (!w.dir j)
  have first : f.atSite 0 ((unitTape p).pos () (j+1+0)) (if b then -1 else 0) := by
    unfold Release at start
    rw [w.follows j] at start
    cases b <;> cases e : w.dir j <;>
      simp [f,FrameOf.atSite,Sibling,orient,e,Geometry.same,size,step] at start ⊢ <;> omega
  obtain ⟨z,l,h,e⟩ := FrameOf.advanceSite (f:=f) (p:=unitTape p) (t:=j+1) (a:=()) first 8
  let u : ℤ := if b then -1 else 0
  have g : Geometry.same (256*u+z) (1024+x) := e.trans mark.2.2
  have a := mark.1
  have d := mark.2.1
  change x ≤ 256 at d
  change z < 256 at h
  cases b <;> norm_num [u, Geometry.same] at g <;> omega

theorem releasedAll {b : Bool} (lo : s ≤ j)
    (start : Release (unitTape p) w s () b)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape p) (j+1) c x ()) :
    9 ≤ j+1+c-(s+1) ∧ (b=false → 10 ≤ j+1+c-(s+1)) := by
  obtain ⟨g,e,_,l,h,_⟩ := releaseSize _ _ start
  constructor
  · by_contra! bad
    by_cases short : c ≤ 7
    · have d := physicalGap _ _ (s+1) (j+1+c-(s+1)) () e
      obtain ⟨z,a,zn,zp,_⟩ := gapBound d l h
      have b := size_mono (show j+1+c-(s+1) ≤ 8 by omega)
      change _ ≤ 256 at b
      rw [Nat.add_sub_of_le (by omega : s+1 ≤ j+1+c)] at a
      have first : (FrameOf.mk (Sibling w j) (!w.dir j)).atSite 0 (w.site (j+1)) 1 := by
        rw [w.follows]
        cases r : w.dir j <;> simp [FrameOf.atSite,Sibling,orient,Geometry.same,size,r,step]
      exact loadGap short mark.2.2 mark.1 mark.2.1 (cone first c) a (by omega) (by omega)
    have eq : c = 8 := by omega
    have ej : s = j := by omega
    subst c s
    exact atStart start mark
  rintro rfl
  apply narrow lo _ mark
  have d : p.site (s+1) = Sibling w s := by
    change Geometry.same (1 * (1 - 2 * ((w.dir s).toNat:ℤ)))
      (((p.site (s+1)).val:ℤ)-(w.site (s+1)).val) at start
    rw [w.follows] at start
    apply Fin.ext
    have y := (p.site (s+1)).isLt
    cases r : w.dir s <;> simp [r,Sibling,Geometry.same,step] at start ⊢ <;> omega
  exact d


section
open Finset
variable {X : Type} {paths : X → Path} {S T : Finset X} {M : ℚ} {b : Bool}
theorem occupiedAll (lo : s ≤ j) (endtime : j+1+c ≤ 44)
    (old : Sparse paths blank S (s+1) M) (sub : T ⊆ S)
    (start : ∀ z ∈ T, Release (unitTape (paths z)) w s () b)
    (stop : ∀ z ∈ T, marked w (paths z) j c x) :
    Sparse paths blank T (j+1+c) (M * (units (j+1+c-(s+1)) b / 2048)) := by
  by_cases e : T.Nonempty
  · obtain ⟨y,hy⟩ := e
    have ages := releasedAll lo (start y hy) (stop y hy)
    have same (z : X) (hz : z ∈ T) : (paths z).site (s+1) = (paths y).site (s+1) := by
      have h := (start z hz).symm.trans (start y hy)
      apply Fin.ext
      simp only [unitTape] at h
      have := ((paths z).site (s+1)).isLt
      have := ((paths y).site (s+1)).isLt
      omega
    have fixed (z : X) (hz : z ∈ T) : (paths z).site (j+1+c) = (paths y).site (j+1+c) :=
      determined (stop z hz).2.2 (stop y hy).2.2
    exact sparseMono paths (Partial.pin old sub (by omega) endtime same fixed) (Subset.refl _)
      (mul_le_mul_of_nonneg_left (rate ages.1 ages.2) (sparseNonneg paths old))
  intro U u _
  rw [show U=∅ from eq_empty_of_forall_notMem fun y hy => e ⟨y,u hy⟩,
      card_empty,Nat.cast_zero,zero_mul]
  apply mul_nonneg (sparseNonneg paths old)
  unfold units
  split_ifs <;> norm_num

#print axioms occupiedAll
end
#print axioms releasedAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
