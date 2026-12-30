import HeavyLogLedger2752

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
variable {B J names I D A R v} {deny : Fin n → Y → Finset (Fin q)}
  {cost : Fin n → Y → Fin q → ℚ}

theorem Setup.previous (u : Setup B J names I D A R v deny cost)
    (g : Fin n → Fin q) (w i : Fin n) (lt : i < w) (eq : g i = g w)
    (gap : ∀ b, i < b → b < w → g b ≠ g w) :
    u.install.edge w (v i).val ≤ Visits.extra u.install g w := by
  have recent := Log.adjacent u.install.request w g (g w) i lt eq gap
  simp only [Visits.extra,recent]
  exact le_add_of_nonneg_left (u.install.hx _ _ _)

theorem Setup.marker (u : Setup B J names I D A R v deny cost)
    (path : Path)
    (edge : ∀ z y, B.edge z y =
      Book.Destination.physicalEdge (B.layout.atSite z) (B.layout.atSite y))
    (g : Fin n → Fin q) (w i : Fin n) (lt : i < w) (eq : g i = g w)
    (gap : ∀ b, i < b → b < w → g b ≠ g w) (mem : (v i).val ∈ A)
    (t : BandSites.Slot) (own : (site B A R v i).role.root = some t)
    (src : Ledger.Physical path B.layout.first (site B A R v i))
    (dst : Ledger.Physical path B.layout.first (site B A R v w)) :
    (Ledger.connection (site B A R v i) (site B A R v w)).delta ≤
      Visits.extra u.install g w := by
  refine le_trans ?_ (u.previous g w i lt eq gap)
  by_cases zero : (Ledger.connection (site B A R v i) (site B A R v w)).delta = 0
  · rw [zero]
    exact u.install.edge_nn _ _
  have ok : B.allowedEdge (v i).val (v w).val := Ledger.eligible path t _ _ own
    (Ledger.send_of_role path _ _ src t own)
    (Ledger.receive_of_role path _ _ dst) zero
  change _ ≤ if (v i).val ∈ A ∧ B.allowedEdge (v i).val (v w).val then
    B.edge (v i).val (v w).val else 0
  rw [if_pos ⟨mem,ok⟩,edge]
  unfold site at own ⊢
  simp [Book.Destination.physicalEdge,own]
end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.Setup.previous
#print axioms MarkerTerms.Menus.Book.Register.Setup.marker
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
