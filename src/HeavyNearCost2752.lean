import HeavyNearSplit2752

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

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (s : Source q) (e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ) (v : Data) (R : Bool → ℕ)

def LiveColumns (hj : j < 36) :=
  ∀ (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k),
    (l 0).fromState.2 = 0 → ∀ S : Finset (Fin q), S.card = (l 0).fromState.1.val →
      Costs k j s l c N d x S v hj (liveSet s k j l D n c N d x S)
        (((R (endFlag l) : ℚ)/2048)^N.val)

theorem cost (hj : j < 36) (h : Selected s k j e b D n c)
    (ordered : ∀ xs ∈ D, Enumerated xs)
    (cols : LiveColumns k j s l D n c v R hj) :
    CostBound s k j e b l v R := by
  apply by_set k s j e b l v R hj
  intro N d x start S card
  refine split_cost k j s l c N d x S v hj (liveSet s k j l D n c N d x S) _
    (by positivity) (fun _ hu => (mem_filter.mp hu).2) ?_ (cols N d x start S card)
    _ (live_bound s k j e b l D n c N d x S h)
  intro u hu
  have hi := (mem_filter.mp hu).1
  have hz := (mem_product.mp (mem_product.mp hi).2).2
  exact ordered _ (mem_sigma.mp hz).1
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.cost
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
