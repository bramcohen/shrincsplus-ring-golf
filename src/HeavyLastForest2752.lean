import HeavyLastRecord2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
def outerFrame (p : Path) (t : ℕ) : FrameOf := ⟨Contacts.Cover.outer p t,false⟩

theorem far_pin (p : Path) (t : ℕ) (y : Site) (x : ℤ)
    (pin : (outerFrame p t).atSite 0 y (1024+(!(p.dir t)).toNat))
    (tip : Tip p t 0 x y) : x = (!(p.dir t)).toNat := by
  obtain ⟨l,h,e⟩ := tip
  cases b : p.dir t <;>
    norm_num [b,outerFrame,Contacts.Cover.outer,Sibling,step,FrameOf.atSite,orient,
      size,same] at l h e pin ⊢ <;> omega

open EndTree (Mark forest)
variable {X : Type} [Fintype X] [DecidableEq X]
  (B : Menus.Book X) (k : Fin 3) (r : Ticket) (t : BandSites.Slot)

def LastBook :=
  ∃ name : Mark → X, B.LateSites k r t (outerFrame (Event.path k r) t.val)
    (!(Event.path k r).dir t.val).toNat name

theorem last_pin (lastSlot : t.val = 43) (book : LastBook B k r t)
    (U : Finset X) (mem : U ∈ B.layout.markers t) (i : X) (hi : i ∈ U) :
    (outerFrame (Event.path k r) t.val).atSite 0 (B.layout.atSite i).point
      (1024+(!(Event.path k r).dir t.val).toNat) := by
  obtain ⟨name,h⟩ := book
  rw [h.fam] at mem
  obtain ⟨V,hv,rfl⟩ := mem_image.mp mem
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have pos := (h.positions V hv z hz).2
  rw [forest,if_pos (show 44-t.val = 1 by omega),mem_singleton] at hv
  rw [hv,mem_singleton] at hz
  subst z
  exact pos

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.far_pin
#print axioms MarkerTerms.Tips.last_pin
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
