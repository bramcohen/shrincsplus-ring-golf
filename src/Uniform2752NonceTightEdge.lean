import Uniform2752NonceTightRoute
import Uniform2752ReaderBalance

/-! NonceTightFees2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace MarkCapacity


variable {q : ℕ} (v : Fin q → Snap sz) (r : IndexAt sz → Fin 14)

def feeTotal : ℚ := ∑ j : Fin (q-4), routedFee r (route (v (idx j)))

theorem total_le : feeTotal v r ≤ feeTotal v (fun _ => 7) :=
  sum_le_sum fun _ _ => routed_le r _

theorem tight_edge (p : Desk sz) (d : Tape q)
    (small : ∀ k, r k ∈ ({11,7,9,4,12,13} : Finset (Fin 14)))
    (tight : feeTotal v (fun _ => 7) ≤ feeTotal v r)
    {k : IndexAt sz} {w : Answer} (edge : Edge p r v d k w) :
    r k = 7 ∧ Edge p (fun _ => 7) v d k w := by
  obtain ⟨j,⟨atKey,_⟩,word⟩ := edge
  refine ⟨?_,j,⟨atKey,?_⟩,word⟩
  · by_contra ne
    apply (not_lt_of_ge tight)
    unfold feeTotal
    refine sum_lt_sum (fun i _ => routed_le r _) ⟨j,mem_univ _,?_⟩
    rw [atKey]
    exact (table_bounds (r k)).2.2 (small k) ne
  · exact Nat.succ_pos _

#print axioms total_le
#print axioms tight_edge
end MarkCapacity
end
end Uniform2754.Compiler.Tape.ReaderService
