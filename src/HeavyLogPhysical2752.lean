import HeavyLogAdjacent2752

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
open Contacts.RootElim
variable (B : Book X)

open Target.Owners
namespace Register
variable {Y : Type} {q n : ℕ} (J : Finset Y) (names : Y → Fin n → Fin q)
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ) (A R : Finset X)
  (v : Fin n ≃ ↥(A ∪ R))
open NearArc
variable (k : Fin 3) (a : Y → Bucket q) (r : Y → Ticket)
  (central near : Fin n → Y → Fin q → ℚ)

structure Exits : Prop where
  width : I.u = 16 ↔ k = 0
  bound : ∀ p ∈ J, MiddleBand.peak k (a p) (r p) (MiddleBand.survivors k (a p) (r p)) ≤ I.e
  receive : ∀ p ∈ J, ∀ w, Ledger.receives (Event.path k (r p)) (site B A R v w)
  regular : ∀ w, ∀ p ∈ J, ∀ i, central w p i ≠ 0 → ∃ t : ℕ,
    (Event.path k (a p i)).site t = (Event.path k (r p)).site t ∧
    (Event.path k (a p i)).site (t+1) ≠ (Event.path k (r p)).site (t+1) ∧
    central w p i = (Leg.mk (t+1) (site B A R v w).role.date
      ((Event.path k (a p i)).site (t+1)).val (site B A R v w).point.val).delta
  small : ∀ w, ∀ p ∈ J, ∑ i, near w p i ≤
    nearCap I.triple (decide ((site B A R v w).role = .guard))
      ((site B A R v w).role.date-I.j) / 2048
  hc : ∀ w, ∀ p ∈ J, ∀ i, 0 ≤ central w p i
  hn : ∀ w, ∀ p ∈ J, ∀ i, 0 ≤ near w p i
  fixed : Local J names (fun w p i => central w p i + near w p i)

namespace Exits
variable {B J names I D A R v k a r central near}
  (u : Exits B J names I A R v k a r central near)

include u in
theorem total (w : Fin n) (p : Y) (hp : p ∈ J) :
    ∑ i, (central w p i + near w p i) ≤ exitLimit B I A R v w := by
  let y := site B A R v w
  refine exit_total k (r p) (a p) I u.width (u.bound p hp) y.role.date y.point.val
    (decide (y.role = .guard)) y.limit ?_ ?_ (central w p) (near w p) (u.regular w p hp) (u.small w p hp)
  · intro g
    rw [of_decide_eq_true g,Role.date]
  simpa only [Ledger.receives,decide_eq_true_eq,y] using u.receive p hp w

def setup (u : Exits B J names I A R v k a r central near)
    (size : I.q = q) (width : 2 ≤ I.u) (live : ∀ i, 1024 < I.u * 2^(B.layout.atSite i).role.date)
    (cut : ∀ i, D i ≤ I.q) {deny : Fin n → Y → Finset (Fin q)}
    (refused : Log.Deductions J names deny (fun w => D (v w).val)) :
    Setup B J names I D A R v deny (fun w p i => central w p i + near w p i) :=
  ⟨size,width,live,cut,refused,fun w p hp i => add_nonneg (u.hc w p hp i) (u.hn w p hp i),
    u.fixed,u.total⟩
end Exits
end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.Exits.total
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
