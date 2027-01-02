import Uniform2754OutsideTripleMandatoryCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
section
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {j s c : ℕ} {x : ℤ} {p w : Path}

private def diverge (s : ℕ) (h : p.site (s+1) = Sibling w s) : Path where
  site t := if t ≤ s then w.site t else p.site t
  dir t := if t < s then w.dir t else if t = s then !w.dir t else p.dir t
  follows t := by
    rcases lt_trichotomy t s with l|l|l
    · rw [if_pos (show t+1 ≤ s by omega),if_pos l.le,if_pos l,w.follows]
    · subst t
      simp [h,Sibling]
    rw [if_neg (show ¬t+1 ≤ s by omega),if_neg (by omega : ¬t ≤ s),
      if_neg (by omega : ¬t < s),if_neg (by omega : ¬t=s),p.follows]

theorem narrow (lo : s ≤ j) (start : p.site (s+1) = Sibling w s)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape p) (j+1) c x ()) :
    10 ≤ j+1+c-(s+1) := by
  have e : (unitTape (diverge s start)).pos () s = w.site s := if_pos le_rfl
  have z : (FrameOf.mk (Sibling w j) (!w.dir j)).marker
      (unitTape (diverge s start)) (j+1) c x () := by
    have h : (unitTape (diverge s start)).pos () (j+1+c) = (unitTape p).pos () (j+1+c) :=
      if_neg (by omega)
    exact ⟨mark.1,mark.2.1,by rw [h];exact mark.2.2⟩
  have := center w lo e z
  omega

private theorem farGap {f : FrameOf} {u b : Site} {z : ℤ}
    (hc : c ≤ 1) (a : f.atSite c u (1024+x)) (xl : 0 ≤ x) (xh : x ≤ size c)
    (q : ∃ y : ℕ,2^c ≤ y ∧ y < 2^(c+1) ∧ f.atSite c b y)
    (e : Geometry.same z ((u.val:ℤ)-b.val)) (l : -768 < z) (h : z < 768) : False := by
  obtain ⟨y,yl,yh,q⟩ := q
  have hh : 0 ≤ (y:ℤ) ∧ y ≤ 3 ∧ x ≤ 2 := by
    interval_cases c <;> norm_num [size] at * <;> omega
  cases r : f.reverse <;>
    simp only [FrameOf.atSite,orient,r,Bool.false_eq_true,if_false,if_true,Geometry.same] at a q e <;>
    omega

theorem wide (lo : s ≤ j) (hc : c ≤ 1)
    (start : Close (unitTape p) w (s+1) () 2)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape p) (j+1) c x ()) :
    9 ≤ j+1+c-(s+1) := by
  by_contra! bad
  obtain ⟨g,l,h,e⟩ := start
  have d := physicalGap _ _ (s+1) (j+1+c-(s+1)) () e
  obtain ⟨z,a,zn,zp,_⟩ := gapBound d l h
  have b := size_mono (show j+1+c-(s+1) ≤ 8 by omega)
  change _ ≤ 256 at b
  rw [Nat.add_sub_of_le (by omega : s+1 ≤ j+1+c)] at a
  have first : (FrameOf.mk (Sibling w j) (!w.dir j)).atSite 0 (w.site (j+1)) 1 := by
    rw [w.follows]
    cases r : w.dir j <;> simp [FrameOf.atSite,Sibling,orient,Geometry.same,size,r,step]
  exact farGap hc mark.2.2 mark.1 mark.2.1 (cone first c) a (by omega) (by omega)

theorem released {b : Bool} (lo : s ≤ j) (hc : c ≤ 1)
    (start : Release (unitTape p) w s () b)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape p) (j+1) c x ()) :
    9 ≤ j+1+c-(s+1) ∧ (b=false → 10 ≤ j+1+c-(s+1)) := by
  obtain ⟨g,e,_,l,h,_⟩ := releaseSize _ _ start
  refine ⟨wide lo hc ⟨g,l,h,e⟩ mark,?_⟩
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

#print axioms narrow
#print axioms wide
#print axioms released
end

open Contacts Cover Batch Paths Finset
def units (n : ℕ) (wide : Bool) : ℚ :=
  if n < 9 then 0 else if n = 9 then (if wide then 4 else 0)
  else if n = 10 then 2 else 1

theorem rate {d : ℕ} {b : Bool} (lo : 9 ≤ d) (h : b=false → 10 ≤ d) :
    Partial.siteRate d ≤ units d b / 2048 := by
  by_cases e : d = 9
  · subst d
    have hb : b=true := by cases b <;> simp_all
    rw [hb];decide +kernel
  by_cases t : d = 10
  · subst d;cases b <;> decide +kernel
  rw [units,if_neg (by omega),if_neg e,if_neg t,Partial.siteRate]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast ceilingPower (by omega : 11 ≤ d) le_rfl

variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {M : ℚ}
    {j s c : ℕ} {x : ℤ} {b : Bool}

def marked (w z : Path) (j c : ℕ) (x : ℤ) :=
  (FrameOf.mk (Sibling w j) (!w.dir j)).marker (unitTape z) (j+1) c x ()

theorem occupied (lo : s ≤ j) (hc : c ≤ 1) (endtime : j+1+c ≤ 44)
    (old : Sparse p blank S (s+1) M) (sub : T ⊆ S)
    (start : ∀ z ∈ T, Release (unitTape (p z)) w s () b)
    (stop : ∀ z ∈ T, marked w (p z) j c x) :
    Sparse p blank T (j+1+c) (M * (units (j+1+c-(s+1)) b / 2048)) := by
  by_cases e : T.Nonempty
  · obtain ⟨y,hy⟩ := e
    have ages := released lo hc (start y hy) (stop y hy)
    have same (z : X) (hz : z ∈ T) : (p z).site (s+1) = (p y).site (s+1) := by
      have h := (start z hz).symm.trans (start y hy)
      apply Fin.ext
      simp only [unitTape] at h
      have := ((p z).site (s+1)).isLt
      have := ((p y).site (s+1)).isLt
      omega
    have fixed (z : X) (hz : z ∈ T) : (p z).site (j+1+c) = (p y).site (j+1+c) :=
      determined (stop z hz).2.2 (stop y hy).2.2
    exact sparseMono p (Partial.pin old sub (by omega) endtime same fixed) (Subset.refl _)
      (mul_le_mul_of_nonneg_left (rate ages.1 ages.2) (sparseNonneg p old))
  intro U u _
  rw [show U=∅ from eq_empty_of_forall_notMem fun y hy => e ⟨y,u hy⟩,
      card_empty,Nat.cast_zero,zero_mul]
  apply mul_nonneg (sparseNonneg p old)
  unfold units
  split_ifs <;> norm_num

theorem initialRate {k t : ℕ} (lo : 11 ≤ k+t) (hu : 1 < 2^k) :
    Partial.startPin (2^k) 0 t .pending ≤ ((2^k:ℕ):ℚ) / (↑(2^k-1:ℕ):ℚ) / 2048 := by
  have up := ceilingPower lo (le_refl _)
  rw [pow_add] at up
  have v := Nat.mul_le_mul_right (2^11) (Nat.sub_le (ceiling (2^k*2^t)) (2^t/2049))
  have z : 0 < ((2^k-1:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hu
  rw [Partial.startPin,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have g : ((ceiling (2^k*2^t)-2^t/2049:ℕ):ℚ) * 2048 ≤ (↑(2^k:ℕ):ℚ) * 2^t := by
    exact_mod_cast v.trans up
  convert mul_le_mul_of_nonneg_right g z.le using 1 <;> ring

#print axioms occupied
#print axioms initialRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
