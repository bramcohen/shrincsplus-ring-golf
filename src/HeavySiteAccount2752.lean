import HeavySiteCoverage2752
import HeavySiteTable2752
import HeavyRootColumn2752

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
open _root_.Uniform2752.Heavy.Middle.Contact (Plan Sinks)

variable (B : Book X) (a : Setting) (M : Fin 11 → Words.Mask)

structure Account (p : Plan) (n : ℕ) (G : ℚ) where
  b : X → ℚ
  P : X → ℚ
  d : X → ℚ
  R : Finset X
  hb : ∀ x, 0 ≤ b x
  hd : ∀ x, 0 ≤ d x
  price : ∀ x, finalBase ((right B.layout.first a M).map B.root)
    (fun y => finalBase ((left B.layout.first a M).map B.root) b y + d y) x ≤ P x
  buy : ∀ t ∈ line B.layout.first a M, Purchase.Covered (B.root t) P
  heads : jointHeads (B.root B.layout.first) P d
  sinks : Sinks p n ≃ ↥R
  guard : ∀ i, P (sinks (.inl i)).val ≤ G/2048
  arrive : ∀ z i, P (sinks (.inr ⟨z,i⟩)).val ≤
    (((p z).slots - (p z).incoming - i.val : ℕ) : ℚ)/2048

variable {p : Plan} {n : ℕ} {G : ℚ}

def table (u : B.Account a M p n G) : Table X (Code X) p n G where
  scheme := B.scheme
  pre := (left B.layout.first a M).map B.menu
  post := (right B.layout.first a M).map B.menu
  first := B.menu B.layout.first
  E := B.allowedEdge
  b := u.b
  P := u.P
  d := u.d
  e := B.edge
  R := u.R
  hb := u.hb
  hd := u.hd
  he := B.nn
  price := by
    simp only [List.map_map]
    exact u.price
  ordinary := by
    rw [root_order B.layout.first a M B]
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact u.buy t ht
  heads := u.heads
  common := by
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
      rfl
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    rfl
  sinks := u.sinks
  guard := u.guard
  arrive := u.arrive

theorem table_product (u : B.Account a M p n G) (v : Data)
    (rate : ∀ t ∈ line B.layout.first a M, B.height t = Paid.unitRate v t.val) :
    (B.table a M u).product =
      (∏ t ∈ Paid.before B.layout.first.val a M, Paid.unitRate v t) *
      (∏ t ∈ Paid.afterSet B.layout.first.val a M, Paid.unitRate v t) :=
  B.product B.layout.first a M v rate
end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.table_product
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
