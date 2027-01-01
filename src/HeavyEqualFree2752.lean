import HeavyEqualCompare2752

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
open BandSites (Role Slot)
variable (p : Path) (j : Slot) (x y : BandSites.Site) (t u : Slot)

theorem at_outer (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (day : x.role.date = u.val+1) (f : FrameOf) (a : ℕ)
    (on : f.atSite a (p.site u.val) (size a))
    (pin : f.atSite (a+1) x.point (1024+size (a+1))) (bit : p.dir u.val = f.turnBit true) :
    x.role = .outer u := by
  have eq := end_point f a 1 _ _ on pin
  refine compare_role p j x t u rx hx (.outer u) (.inr (.inr (.inl rfl))) day ?_
  change same x.point.val ((p.site (u.val+1)).val+1024+(if p.dir u.val then -1 else 2) : ℤ)
  rw [p.follows,bit]
  cases rev : f.reverse <;>
    norm_num [FrameOf.turnBit,size,rev,same,step] at eq ⊢ <;> omega

theorem at_marker (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (i : Fin 8) (day : x.role.date = u.val+2+i.val) (f : FrameOf) (a : ℕ)
    (on : f.atSite a (p.site u.val) (size a))
    (pin : f.atSite (a+(i.val+2)) x.point (1024+size (a+(i.val+2))))
    (bit : p.dir u.val = f.turnBit true) : x.role = .marker u i := by
  have eq := end_point f a (i.val+2) _ _ on pin
  rw [size_add] at eq
  refine compare_role p j x t u rx hx (.marker u i) (.inr (.inr (.inr ⟨i,rfl⟩))) day ?_
  change ∃ z : ℤ, Tip p u.val i z x.point
  have pos : 0 ≤ size i.val := le_trans (by decide) (size_pos _)
  refine ⟨if f.reverse then size i.val else 0,by split <;> omega,by split <;> omega,?_⟩
  rw [bit]
  have two : size 2 = 4 := by decide
  rw [two] at eq
  cases rev : f.reverse <;>
    simp [FrameOf.turnBit,rev,same] at eq ⊢ <;> ring_nf at eq ⊢ <;> exact eq


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.at_outer
#print axioms MarkerTerms.Tips.at_marker
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
