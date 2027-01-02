import Uniform2754ChainRepairAnchor
import Uniform2754ChainRepairExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {u t : ℕ}
section
theorem shows (m : Reentry.event a w t≠.silent) (l : s≤t) (h : t≤45) :
    ∃ y, y≤t ∧ exposedAt s w a y := by
  induction t,l using Nat.le_induction with
  | base =>
    refine ⟨s,le_rfl,le_rfl,h,?_⟩
    by_cases c : a.site s=w.site s
    · exact Or.inl ⟨rfl,c⟩
    refine Or.inr ⟨w.site s,?_,?_⟩
    · simpa using tapeReach w.site w.dir w.follows s 0
    by_contra miss
    have diff (b d) : step (a.site s) b ≠ step (w.site s) d := fun p => miss (aliasNeeded c p)
    exact m (by simp [Reentry.event,emit,c,diff])
  | succ t lo ih =>
    by_cases c : a.site (t+1)=w.site (t+1)
    · have p : Reentry.event a w t≠.silent := by
        intro e
        have z : (Reentry.event a w (t+1)).central=true := (startEq _ _ _ _).mpr c
        rw [←eventCarry,e] at z
        contradiction
      obtain ⟨y,q,u⟩ := ih p (by omega)
      exact ⟨y,by omega,u⟩
    refine ⟨t+1,le_rfl,by omega,h,Or.inr ⟨w.site (t+1),?_,?_⟩⟩
    · simpa only [Nat.add_sub_of_le (show s≤t+1 by omega)] using
        tapeReach w.site w.dir w.follows s (t+1-s)
    by_contra miss
    have diff (b d) : step (a.site (t+1)) b ≠ step (w.site (t+1)) d := fun p => miss (aliasNeeded c p)
    exact m (by simp [Reentry.event,emit,c,diff])

theorem outerShows {i j : ℕ} {x : ℤ}
    (m : markAt a w i j x) (l : s≤ i) (h : i+1+j≤45) (g : x<size j) :
    exposedAt s w a (i+1+j) := by
  obtain ⟨hx,_,u⟩ := m
  let f := frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  have e₁ : Geometry.reaches (w.site s).val (i+1-s) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by omega)
      (by simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows s (i-s))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  have chain {x y z : ℤ} {m n : ℕ} (a : Geometry.reaches x m y)
      (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
    induction n generalizing z with
    | zero =>
      obtain ⟨v,l,u,e⟩ := a
      exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
    | succ n ih =>
      obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
      exact oneStep.mpr ⟨v,d,ih t,c,e⟩
  refine ⟨by omega,h,Or.inr ⟨z,?_,?_⟩⟩
  · rw [show i+1+j-s=i+1-s+j by omega];exact chain e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega
#print axioms shows
#print axioms outerShows
end

def arrival (a w : Contacts.Path) (u : ℕ) :=
  u≤36 ∨ lit (w.site 36) 36 a u ∨
  ∃ i<36,∃ j≤8,u=i+1+j ∧ ∃ x, x<size j ∧ markAt a w i j x

theorem illuminated (p : exposedAt 36 w a t) : lit (w.site 36) 36 a t := by
  have zero (x : Site) (t : ℕ) : normal 0 36 t x=x := by
    apply Fin.ext
    simp only [normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) p le_rfl p.2.1 (zero _ _).symm
  rw [zero] at e
  exact e

theorem arrival.quiet (h : arrival a w u) (l : 36≤t) (p : t<u) :
    Reentry.event a w t=.silent := by
  rcases h with m|m|⟨i,hi,j,hj,rfl,x,b,g⟩
  · omega
  · by_contra bad
    obtain ⟨q,qt,qe⟩ := shows bad l (by have := m.2.1;omega)
    have := lit.unique m (illuminated qe)
    omega
  exact afterSilent g hj b (by omega) (by omega)

theorem arrival.outer {i j : ℕ} {x : ℤ} (h : arrival a w u) (l : 36≤ i) (p : i+1+j≤45)
    (m : markAt a w i j x) (lt : x<size j) : u≤ i+1+j := by
  rcases h with g|g|⟨a',ha,n,hn,rfl,y,b,e⟩
  · omega
  · exact (lit.unique g (illuminated (outerShows m l p lt))).le
  have z : markAt a w (a'+1+(i-(a'+1))) j x := by
    rwa [Nat.add_sub_of_le (by omega : a'+1≤ i)]
  have d := (laterOuter e hn b z lt).1
  omega

theorem arrival.ofHit {s : ℕ} {t : Wide.Ticket} (hi : s+4≤36)
    (e : t.keeps s a w) : arrival a w (s+t.d.val+1+t.j) := by
  obtain ⟨x,l,g,h⟩ := inGroup.hit e
  have := size_pos t.j
  exact Or.inr (Or.inr ⟨s+t.d.val,by omega,t.j,t.small,rfl,x,by omega,l,by omega,h⟩)
#print axioms arrival.quiet
#print axioms arrival.outer
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
