import HeavySiteSinks2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites Uniform2752InteriorBandTransport
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Heavy.Middle
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open MiddleBook.WordTariff MiddleBook.WordTariff.Histories

variable (K : Uniform2752InteriorBandRates.Consts) (A : Vectors I.j)
  (L : Layout X) (D : X → ℕ) {q : ℕ} (k : Fin 3) (a : Batch.Bucket q)
  (r : Ticket) (v : Data) (f : Setting)

open Codes
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)

structure Assembly (free : Setting) (C : Type) (n : ℕ) (G : ℚ) where
  scheme : Scheme X C
  pre : List (Menu scheme)
  post : List (Menu scheme)
  front : Menu scheme
  E : X → X → Prop
  d : X → ℚ
  e : X → X → ℚ
  R : Finset X
  hd : ∀ x, 0 ≤ d x
  he : ∀ x y, 0 ≤ e x y
  pos : Positive K I
  live : ∀ x, 1024 < I.u * 2^(L.atSite x).role.date
  direct : I.direct = Frame.allowances I.triple
  cert : ∀ g, Certified (I.tables g) g
  slots : List Slot
  roots : Slot → Root X
  ordered : pre.map Menu.root ++ post.map Menu.root = slots.map roots
  selects : Selections I K A L roots (Event.path k r) slots
  paid : ∀ t ∈ slots, t.val ∈ MarkerTerms.Paid.dates I.j free (Meeting.actual k a r)
  deduct : ∀ x, D x ≤ I.q
  fee : ∀ x, d x * 2048 ≤ first I.triple (decide ((L.atSite x).role = .guard))
    ((L.atSite x).role.date-I.j)
  ordinary : ∀ w ∈ pre.map Menu.root ++ post.map Menu.root, ∀ J,
    acquire w.coeff (upper I K A L D k a r) J ≤ w.H * ∏ x ∈ J, w.a x
  heads : jointHeads front.root (upper I K A L D k a r) d
  common : ∀ w ∈ pre.map Menu.root ++ front.root :: post.map Menu.root, w.edge = e
  sinks : Sinks (plan v k (physicalPath k a r I.j) f) n ≃ ↥R
  guard : ∀ i, (L.atSite (sinks (.inl i)).val).role = .guard
  cost : quote I K A k a r .guard ≤ G
  nn : 0 ≤ G
  caps : Arrivals I K A k a r v
  arrived : ∀ z h, let x := (sinks (.inr ⟨z,h⟩)).val
    (∃ i t, (L.atSite x).role = .arrival t ∧ t.val = time z i) ∧
    D x = (plan v k (physicalPath k a r I.j) f z).incoming + h.val

def assemble {free : Setting} {C : Type} {n : ℕ} {G : ℚ}
    (u : Assembly I K A L D k a r v f free C n G) :
    Table X C (plan v k (physicalPath k a r I.j) f) n G where
  scheme := u.scheme
  pre := u.pre
  post := u.post
  first := u.front
  E := u.E
  b := basis I L D
  P := upper I K A L D k a r
  d := u.d
  e := u.e
  R := u.R
  hb x := base_nn I _ _ u.pos.u (u.live x) (u.deduct x)
  hd := u.hd
  he := u.he
  price x := (retained_price I K A L u.roots x (Event.path k r) k a r free
    u.pos (u.live x) u.direct u.cert _ _ u.slots u.ordered u.selects u.paid
    (basis I L D) u.d (D x) rfl (u.fee x)).trans (le_max_right _ _)
  ordinary := u.ordinary
  heads := u.heads
  common := u.common
  sinks := u.sinks
  guard i := guard_sink I K A L D k a r u.nn u.cost _ (u.guard i)
  arrive z i := arrival_sink I K A L D k a r v f u.caps _ z i.val
    (u.arrived z i).1 (u.arrived z i).2
end Ledger

#print axioms Ledger.assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
