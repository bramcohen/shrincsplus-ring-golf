import HeavySiteInstall2752
import HeavyCarryRecords2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

def accept (i : ↥T) := test i.val.1.val.2.2 (W.seen k (unpack q (t i)).1)

def present :=
  ∀ i : ↥T, key i.val.1.val.2.2 ∈ W.choices

def physicalMenus :=
  ∀ i : ↥T, ∀ u ∈ line W.layout.first free (Paid.masks k l x f y),
    W.Coverage (q:=q) k (unpack q (t i)).2 u

theorem charged {F G : ℚ} (near : Bool)
    (u : W.Account free (Paid.masks k l x f y) (plan v k l f) N.val G)
    (data : Paid.Carry.Rows k W.layout.first.val l N x f B h T S v y s d t)
    (gate : ∀ a r, s.gate W.layout.first.val a r →
      Event.regular k a r ∧ Paid.prior k W.layout.first.val a r)
    (listed : W.present k l N f B T)
    (menus : W.physicalMenus k l N x f free B T y t)
    (frontPrice : (1/2:ℚ)^near.toNat * W.height W.layout.first * (G/2048)^N.val = F)
    (rate : ∀ z ∈ line W.layout.first free (Paid.masks k l x f y),
      W.height z = Paid.unitRate v z.val)
    (record : ∀ cs ∈ Donor.Codes.choices W.scheme (W.allMenus free (Paid.masks k l x f y)).reverse,
      (passing univ (W.accept k l N f B T t) cs).Nonempty →
      Paid.Carry.Schedule k W.layout.first.val l N x f B h T S y t W.scheme W.allowedEdge u.b
        W.edge u.R (W.accept k l N f B T t) cs near) :
    Paid.Charged k W.layout.first.val l N x f free v B W.cells S y T F G := by
  refine Paid.Charged.by_table (W.table free _ u) (W.accept k l N f B T t) near
    frontPrice (W.table_product free _ u v rate) ?_ ?_ ?_
  · intro i
    exact (W.first_score i.val.1.val.2.2 (W.seen k (unpack q (t i)).1) (listed i)).ge
  · intro i
    obtain ⟨reg,preOK⟩ := gate _ _ (data.trial i).good.1
    exact W.all_paid k (unpack q (t i)).1 (unpack q (t i)).2 free i.val.1.val.2.2
      reg preOK _ (data.trial i).mask_eq (menus i)
  intro cs hcs live
  exact Paid.Carry.recorded k W.layout.first.val l N x f B h T S v y s d t W.scheme
    W.allowedEdge u.b W.edge u.R (W.accept k l N f B T t) cs near data live (record cs hcs live)
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.charged
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
