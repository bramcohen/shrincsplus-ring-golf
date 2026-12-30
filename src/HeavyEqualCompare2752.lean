import HeavyEqualFirst2752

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

theorem compare_role (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (r : Role) (hr : Anchor r u) (day : x.role.date = r.date)
    (real : (Ledger.target p).Realizes j ⟨r,x.point,day ▸ x.limit⟩) :
    x.role = r := by
  let s : BandSites.Site := ⟨r,x.point,day ▸ x.limit⟩
  have rs : Ledger.Physical p j s := by
    refine ⟨real,?_,?_⟩
    · intro a i e
      change r = .first a i at e
      rw [e] at hr
      simp [Anchor] at hr
    intro e
    change r = .guard at e
    rw [e] at hr
    simp [Anchor] at hr
  exact same_role p j x s t u rx rs hx hr day rfl

theorem at_turn (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (day : x.role.date = u.val) (f : FrameOf) (a : ℕ)
    (on : f.atSite a (p.site u.val) (size a))
    (pin : f.atSite a x.point (1024+size a)) (b : Bool) (bit : p.dir u.val = f.turnBit b) :
    x.role = if b then .direct u else .arrival u := by
  have eq := end_point f a 0 _ _ on pin
  cases b
  · refine compare_role p j x t u rx hx (.arrival u) (.inr (.inl rfl)) day ?_
    change same x.point.val ((p.site u.val).val+1024+(p.dir u.val).toNat : ℤ)
    rw [bit]
    cases rev : f.reverse <;> norm_num [FrameOf.turnBit,size,rev] at eq ⊢ <;> exact eq
  refine compare_role p j x t u rx hx (.direct u) (.inl rfl) day ?_
  change same x.point.val ((p.site u.val).val+1024+(!(p.dir u.val)).toNat : ℤ)
  rw [bit]
  cases rev : f.reverse <;> norm_num [FrameOf.turnBit,size,rev] at eq ⊢ <;> exact eq


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.compare_role
#print axioms MarkerTerms.Tips.at_turn
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
