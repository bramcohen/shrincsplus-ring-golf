import HeavyHeadPhysical2752
import HeavyCarryDeductions2752
import HeavyVisitCover2752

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
def samePrefix (w : Fin n) (s : Log.State n (Fin q)) (p : Y) :=
  p ∈ J ∧ Log.pre w.val (names p) = s

variable (cost : Fin n → Y → Fin q → ℚ)

def lookup (w : Fin n) (s : Log.State n (Fin q)) (i : Fin q) :=
  if h : ∃ p, samePrefix J names w s p then cost w (Classical.choose h) i else 0

def Local :=
  ∀ w : Fin n, ∀ p ∈ J, ∀ r ∈ J, Log.pre w.val (names p) = Log.pre w.val (names r) →
    cost w p = cost w r

theorem lookup_eq (h : Local J names cost) (w : Fin n) (p : Y) (hp : p ∈ J) :
    lookup J names cost w (Log.pre w.val (names p)) = cost w p := by
  have e : ∃ r, samePrefix J names w (Log.pre w.val (names p)) r := ⟨p,hp,rfl⟩
  funext i
  unfold lookup
  rw [dif_pos e]
  exact congrFun (h w _ (Classical.choose_spec e).1 p hp (Classical.choose_spec e).2) i

theorem lookup_nn (nn : ∀ w, ∀ p ∈ J, ∀ i, 0 ≤ cost w p i)
    (w : Fin n) (s : Log.State n (Fin q)) (i : Fin q) :
    0 ≤ lookup J names cost w s i := by
  unfold lookup
  split
  · rename_i e
    exact nn w _ (Classical.choose_spec e).1 i
  exact le_rfl

theorem lookup_cap (h : Local J names cost) (u : Fin n → ℚ)
    (cap : ∀ w, ∀ p ∈ J, ∑ i, cost w p i ≤ u w) (w : Fin n)
    (g : Fin n → Fin q) (hg : g ∈ J.image names) :
    ∑ i, lookup J names cost w (Log.pre w.val g) i ≤ u w := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
  rw [lookup_eq J names cost h w p hp]
  exact cap w p hp
end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.lookup_eq
#print axioms MarkerTerms.Menus.Book.Register.lookup_nn
#print axioms MarkerTerms.Menus.Book.Register.lookup_cap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
