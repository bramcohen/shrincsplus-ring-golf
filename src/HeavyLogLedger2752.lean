import HeavyLogExit2752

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
def site (w : Fin n) := B.layout.atSite (v w).val

def exitLimit (w : Fin n) :=
  Ledger.exitCap I (site B A R v w).role.date (decide ((site B A R v w).role = .guard))

structure Setup (deny : Fin n → Y → Finset (Fin q)) (cost : Fin n → Y → Fin q → ℚ) : Prop where
  size : I.q = q
  width : 2 ≤ I.u
  live : ∀ i, 1024 < I.u * 2^(B.layout.atSite i).role.date
  cut : ∀ i, D i ≤ I.q
  refused : Log.Deductions J names deny (fun w => D (v w).val)
  nn : ∀ w, ∀ p ∈ J, ∀ i, 0 ≤ cost w p i
  past : Local J names cost
  total : ∀ w, ∀ p ∈ J, ∑ i, cost w p i ≤ exitLimit B I A R v w

variable {B J names I D A R v} {deny : Fin n → Y → Finset (Fin q)}
  {cost : Fin n → Y → Fin q → ℚ}

def Setup.install (u : Setup B J names I D A R v deny cost) :
    Log.Budget B.allowedEdge (Ledger.basis I B.layout D) B.edge R A (J.image names) where
  p := v
  width := I.u
  date w := (site B A R v w).role.date
  excluded := Log.excluded J names deny
  deduction w := D (v w).val
  exits := lookup J names cost
  exitCap := exitLimit B I A R v
  hb i := Ledger.base_nn I _ _ u.width (u.live i) (u.cut i)
  he := B.nn
  hx := lookup_nn J names cost u.nn
  fits := Log.fits J names deny u.refused
  size := Log.size J names deny u.refused
  total := lookup_cap J names cost u.past _ u.total
  budget w := by
    rw [Fintype.card_fin,← u.size]
    exact (Ledger.budget I _ _ u.width (u.live (v w).val) (D (v w).val)).le

theorem Setup.paid (u : Setup B J names I D A R v deny cost)
    (w : Fin n) (p : Y) (hp : p ∈ J) :
    cost w p (names p w) ≤ Visits.extra u.install (names p) w := by
  have eq : u.install.exits w (Log.pre w.val (names p)) = cost w p :=
    lookup_eq J names cost u.past w p hp
  simp only [Visits.extra,eq]
  apply le_add_of_nonneg_right
  cases Log.recent u.install.request w (Log.pre w.val (names p)) (names p w) with
  | none => exact le_rfl
  | some i => exact u.install.edge_nn _ _
end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.Setup.paid
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
