import HeavyEqualGrid2752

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
open BandSites (Slot)
variable {X : Type} [Fintype X] [DecidableEq X] (B : Menus.Book X)
  (k : Fin 3) (r : Ticket)

def Interior44 (p : Path) (y : BandSites.Site) :=
  y.role.date = 44 → ∀ t : Slot, ∀ i, y.role = .marker t i → ∀ x, Tip p t.val i x y.point →
    size i.val = 128 → 0 < x ∧ x < size i.val

theorem seven_age (i : Fin 8) (eq : size i.val = 128) : i = 7 := by
  fin_cases i <;> norm_num [size] at eq ⊢

theorem interior (q : ℕ) (own : B.Owned)
    (ts : List Slot) (cs : List (Code X)) (A R : Finset X)
    (ok : cs ∈ Donor.Codes.choices B.scheme (ts.map B.menu))
    (eq : collect B.scheme B.allowedEdge cs = some A)
    (sink : ∀ i ∈ R, (B.layout.atSite i).role.root = none)
    (middle : ∀ t ∈ ts, t ≠ B.layout.first → t.val = 35 → Grid35 B k r t q)
    (front : ∀ x ∈ A, ∀ i, (B.layout.atSite x).role ≠ .marker B.layout.first i)
    (x : X) (hx : x ∈ A ∪ R) :
    Interior44 (Event.path k r) (B.layout.atSite x) := by
  intro date t i role a tip sz
  have age := seven_age i sz
  subst i
  rw [role,BandSites.Role.date] at date
  have day : t.val = 35 := by norm_num at date; omega
  have root : (B.layout.atSite x).role.root = some t := by rw [role,BandSites.Role.root]
  rcases mem_union.mp hx with old|last
  · obtain ⟨s,hs,c,hc,mem⟩ := owner_choice B ts cs A ok eq x old
    have e : s = t := Option.some.inj ((B.owns own s c hc x mem).symm.trans root)
    subst s
    have diff : t ≠ B.layout.first := by
      intro same
      rw [same] at role
      exact front x old 7 role
    obtain ⟨U,hu,member⟩ := belongs B t diff c hc x mem 7 role
    rw [sz]
    exact interior35 B k r t q (middle t hs diff day) day U hu x member role a tip
  rw [sink x last] at root
  contradiction


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.seven_age
#print axioms MarkerTerms.Tips.interior
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
