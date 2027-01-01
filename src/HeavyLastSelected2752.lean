import HeavyLastChoice2752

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
open Menus Donor.Codes
variable {X : Type} [Fintype X] [DecidableEq X] (B : Menus.Book X)
  (k : Fin 3) (r : Ticket)

theorem zero_age (i : Fin 8) (one : size i.val = 1) : i = 0 := by
  fin_cases i <;> norm_num [size] at one ⊢

theorem retained (early : B.layout.first.val < 36) (own : B.Owned)
    (ts : List BandSites.Slot) (cs : List (Code X)) (A R : Finset X)
    (ok : cs ∈ Donor.Codes.choices B.scheme (ts.map B.menu))
    (eq : collect B.scheme B.allowedEdge cs = some A)
    (sink : ∀ i ∈ R, (B.layout.atSite i).role.root = none)
    (late : ∀ t ∈ ts, t.val = 43 → LastBook B k r t) (x : X) (hx : x ∈ A ∪ R) :
    Retains (Event.path k r) (B.layout.atSite x) := by
  intro date t i role a tip one
  have zero := zero_age i one
  subst i
  rw [role,BandSites.Role.date] at date
  have lastSlot : t.val = 43 := by simp only [Fin.val_zero] at date; omega
  have root : (B.layout.atSite x).role.root = some t := by rw [role,BandSites.Role.root]
  rcases mem_union.mp hx with old|last
  · obtain ⟨s,hs,c,hc,mem⟩ := owner_choice B ts cs A ok eq x old
    have e : s = t := Option.some.inj ((B.owns own s c hc x mem).symm.trans root)
    subst s
    have diff : t ≠ B.layout.first := by intro same; rw [same] at lastSlot; omega
    obtain ⟨U,hu,member⟩ := belongs B t diff c hc x mem 0 role
    exact far_pin _ _ _ _ (last_pin B k r t lastSlot (late t hs lastSlot) U hu x member) tip
  rw [sink x last] at root
  contradiction

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.zero_age
#print axioms MarkerTerms.Tips.retained
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
