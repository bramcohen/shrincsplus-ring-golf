import Alias29WaveDemand
import Alias29ContactsMarkDistinct
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] (p : Tapes H) (f : FrameOf) (t h : ℕ) (l w : ℤ)
def localKnown := (known p t).filter fun y => ∃ z, l ≤ z ∧ z < l+w ∧ f.atSite h y z
def childAt (d : Site × Bool) := step d.1 (f.turnBit d.2)
theorem distinctChild (width : w ≤ 1024) :
    Set.InjOn (childAt f) (↑(localKnown p f t h l w ×ˢ (univ : Finset Bool))) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy e
  obtain ⟨z,u,v,m⟩ := (mem_filter.mp (mem_product.mp hx).1).2
  obtain ⟨s,c,d,n⟩ := (mem_filter.mp (mem_product.mp hy).1).2
  have g : step x (f.turnBit a) = step y (f.turnBit b) := e
  have q := f.stepSite m a
  rw [g] at q
  have j := f.stepSite n b
  have r : Geometry.same (2*z+a.toNat) (2*s+b.toNat) := Eq.trans (Eq.symm q) j
  have xz : z=s ∧ a=b := by
    have pa := bitNat a
    have pb := bitNat b
    unfold bit at pa pb
    have eq : 2*z+(a.toNat:ℤ)=2*s+b.toNat := by
      rcases lt_trichotomy (2*z+(a.toNat:ℤ)) (2*s+b.toNat) with e|e|e
      · exact (different e (by omega) r).elim
      · exact e
      exact (different e (by omega) r.symm).elim
    clear r
    have k : z=s ∧ a.toNat=b.toNat := by omega
    exact ⟨k.1,by have a' := k.2;cases a <;> cases b <;> simp_all only [Bool.toNat_true,Bool.toNat_false,and_false,and_true,Nat.zero_ne_one,Nat.one_ne_zero]⟩
  rw [xz.1] at m
  exact Prod.ext (FrameOf.siteUnique m n) xz.2
theorem localStep (width : w ≤ 1024) (time : t<46) :
    (localKnown p f t h l w).card * 2 ≤
      (localKnown p f (t+1) (h+1) (2*l) (2*w)).card + Fintype.card H := by
  let S := localKnown p f t h l w ×ˢ (univ : Finset Bool)
  let a (j : H) := step (p.pos j t) (!(p.dir j t))
  have sub : S.image (childAt f) ⊆ localKnown p f (t+1) (h+1) (2*l) (2*w) ∪ univ.image a := by
    intro y hy
    obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨r,z,c,d,m⟩ := mem_filter.mp (mem_product.mp hx).1
    have u := (mem_filter.mp r).2
    rw [show 46-t=46-(t+1)+1 by omega,Joined] at u
    rcases u (f.turnBit b) with v|⟨j,e⟩
    · have e := bitNat b
      unfold bit at e
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,
        _,by omega,by omega,f.stepSite m b⟩)
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn (distinctChild p f t h l w width),card_product,card_univ,Fintype.card_bool] at q
  exact q.trans (Nat.add_le_add_left (card_image_le.trans card_univ.le) _)
#print axioms localStep
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
