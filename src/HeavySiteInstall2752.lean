import HeavySiteAccount2752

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
open Uniform2752InteriorBandRates Uniform2752InteriorBandTransport
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)

variable (B : Book X) (I : Uniform2752InteriorBandRates.Inputs)
  (K : Uniform2752InteriorBandRates.Consts) (A : Ledger.Vectors I.j)
  (D : X → ℕ) {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (v : Data)
  (f free : Setting) (M : Fin 11 → Words.Mask)

structure Rates (n : ℕ) (G : ℚ) where
  d : X → ℚ
  R : Finset X
  hd : ∀ x, 0 ≤ d x
  pos : Positive K I
  live : ∀ x, 1024 < I.u * 2^(B.layout.atSite x).role.date
  direct : I.direct = Contacts.Sieve.Large.Direct.Frame.allowances I.triple
  cert : ∀ g, Certified (I.tables g) g
  mask : M = Meeting.actual k a r
  selects : Ledger.Selections I K A B.layout B.root (Event.path k r) (line B.layout.first free M)
  deduct : ∀ x, D x ≤ I.q
  fee : ∀ x, d x * 2048 ≤ Ledger.first I.triple (decide ((B.layout.atSite x).role = .guard))
    ((B.layout.atSite x).role.date-I.j)
  buy : ∀ t ∈ line B.layout.first free M,
    Purchase.Covered (B.root t) (Ledger.upper I K A B.layout D k a r)
  heads : jointHeads (B.root B.layout.first) (Ledger.upper I K A B.layout D k a r) d
  sinks : Sinks (plan v k (physicalPath k a r I.j) f) n ≃ ↥R
  guard : ∀ i, (B.layout.atSite (sinks (.inl i)).val).role = .guard
  cost : Ledger.quote I K A k a r .guard ≤ G
  nn : 0 ≤ G
  caps : Ledger.Arrivals I K A k a r v
  arrived : ∀ z h, let x := (sinks (.inr ⟨z,h⟩)).val
    (∃ i t, (B.layout.atSite x).role = .arrival t ∧ t.val = time z i) ∧
    D x = (plan v k (physicalPath k a r I.j) f z).incoming + h.val

variable {n : ℕ} {G : ℚ} (u : B.Rates I K A D k a r v f free M n G)

def install (u : B.Rates I K A D k a r v f free M n G) :
    B.Account free M (plan v k (physicalPath k a r I.j) f) n G where
  b := Ledger.basis I B.layout D
  P := Ledger.upper I K A B.layout D k a r
  d := u.d
  R := u.R
  hb x := Ledger.base_nn I _ _ u.pos.u (u.live x) (u.deduct x)
  hd := u.hd
  price x := by
    have paid (t) (ht : t ∈ line B.layout.first free M) :
        t.val ∈ Paid.dates I.j free (Meeting.actual k a r) := by
      have h := (on_line B.layout.first free M t).mp ht
      rw [u.selects.start,u.mask] at h
      exact h
    refine le_trans ?_ (le_max_right _ _)
    exact Ledger.retained_price I K A B.layout B.root x (Event.path k r) k a r free
      u.pos (u.live x) u.direct u.cert ((left B.layout.first free M).map B.root)
      ((right B.layout.first free M).map B.root) _ (by rw [line,List.map_append]) u.selects paid
      (Ledger.basis I B.layout D) u.d (D x) rfl (u.fee x)
  buy := u.buy
  heads := u.heads
  sinks := u.sinks
  guard i := Ledger.guard_sink I K A B.layout D k a r u.nn u.cost _ (u.guard i)
  arrive z i := Ledger.arrival_sink I K A B.layout D k a r v f u.caps _ z i.val
    (u.arrived z i).1 (u.arrived z i).2

theorem sinks_free (x : X) (hx : x ∈ u.R) : (B.layout.atSite x).role.root = none := by
  obtain ⟨key,eq⟩ := u.sinks.surjective ⟨x,hx⟩
  have e := congrArg Subtype.val eq
  change (u.sinks key).val = x at e
  rw [← e]
  rcases key with i|⟨z,h⟩
  · rw [u.guard,Role.root]
  obtain ⟨_,_,role,_⟩ := (u.arrived z h).1
  rw [role,Role.root]
end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.sinks_free
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
