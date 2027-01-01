import HeavyEqualArrival2752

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
open Contacts.Sieve.Later Contacts.Sieve.Columns.Fanout
open BandSites (Slot)
theorem inner_pin (p : Path) (t : ℕ) (f : FrameOf) (x : ℤ) (y : Site)
    (outer : f.site = Contacts.Cover.outer p t)
    (z : ℕ) (lo : 0 < z) (hi : z < 128)
    (pin : f.atSite 7 y (1024+z)) (tip : Tip p t 7 x y) : 0 < x ∧ x < 128 := by
  obtain ⟨l,h,e⟩ := tip
  cases rev : f.reverse <;> cases b : p.dir t <;>
    norm_num [FrameOf.atSite,orient,size,same,outer,rev,Contacts.Cover.outer,Sibling,
      step,b] at l h e pin ⊢ <;> omega

variable {X : Type} [Fintype X] [DecidableEq X] (B : Menus.Book X)
  (k : Fin 3) (r : Ticket) (t : Slot)

def Grid35 (q : ℕ) :=
  ∃ g : B.PolynomialSites (q:=q) k r t, ∀ x ∈ g.S, ¬ Grid.removed t.val (g.key x)

theorem interior35 (q : ℕ) (book : Grid35 B k r t q) (date : t.val = 35)
    (U : Finset X) (mem : U ∈ B.layout.markers t) (i : X) (hi : i ∈ U)
    (role : (B.layout.atSite i).role = .marker t 7) (x : ℤ)
    (tip : Tip (Event.path k r) t.val 7 x (B.layout.atSite i).point) :
    0 < x ∧ x < 128 := by
  obtain ⟨g,keep⟩ := book
  rw [g.fam] at mem
  have h : i ∈ g.S := (mem_powerset.mp (mem_filter.mp mem).1) hi
  obtain ⟨day,pin⟩ := g.grid.positions i h
  rw [role,BandSites.Role.date] at day
  have age : (g.key i).1.val = 7 := by norm_num at day; omega
  have valid := g.grid.valid i h
  unfold Grid.valid at valid
  rw [age] at valid pin
  have inner := keep i h
  simp only [Grid.removed,date,age,true_and,not_or] at inner
  exact inner_pin _ _ _ _ _ g.outer _ (by omega) (by omega) pin tip


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.inner_pin
#print axioms MarkerTerms.Tips.interior35
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
