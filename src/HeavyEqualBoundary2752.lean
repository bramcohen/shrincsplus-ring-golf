import HeavyEqualFree2752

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
open Target
variable (k : Fin 3) (r : Ticket) (hj : j.val < 36)

theorem first_bit (a : ℕ) (ha : a < 6)
    (one : firstOne (take j.val hj (Reentry.draw k r).1.2) a = true) :
    (Event.path k r).dir (j.val+1+a) = (firstFrame k r j.val).turnBit true := by
  rw [firstOne,Bool.and_eq_true] at one
  have hz := one.2
  unfold turnAt at hz
  have he : (⟨a%6,by omega⟩ : Fin 6) = ⟨a,ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
  rw [he,physical_bit] at hz
  change Event.turn r (j.val+1+a) = _
  rw [show j.val+1+a=j.val+a+1 by omega]
  cases e : (firstFrame k r j.val).reverse <;> cases b : Event.turn r (j.val+a+1) <;>
    simp [FrameOf.turnBit,e,b] at hz ⊢

theorem free_root (rx : Ledger.Physical (Event.path k r) j x) (hx : Anchor x.role t)
    (m a : ℕ) (hm : m < 6) (ha : a ≤ m) (hu : u.val = j.val+1+a)
    (one : firstOne (take j.val hj (Reentry.draw k r).1.2) a = true)
    (day : x.role.date = j.val+1+m)
    (pin : (firstFrame k r j.val).atSite m x.point (1024+size m)) :
    x.role.root = some u := by
  have zero : NearArc.zeroPrefix k r j.val hj a := by
    rw [firstOne,Bool.and_eq_true] at one
    exact one.1
  have on := NearArc.at_size k r j.val hj (show a ≤ 6 by omega) zero
  have bit := first_bit j k r hj a (by omega) one
  rw [← hu] at on bit
  rcases ha.eq_or_lt with e|lt
  · subst m
    have eq := at_turn _ j x t u rx hx (by omega) _ a on pin true bit
    rw [eq]
    rfl
  by_cases e : m = a+1
  · subst m
    rw [at_outer _ j x t u rx hx (by omega) _ a on pin bit,Role.root]
  let i : Fin 8 := ⟨m-a-2,by omega⟩
  have age : m = a+(i.val+2) := by dsimp [i]; omega
  rw [age] at pin
  rw [at_marker _ j x t u rx hx i (by omega) _ a on pin bit,Role.root]


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.first_bit
#print axioms MarkerTerms.Tips.free_root
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
