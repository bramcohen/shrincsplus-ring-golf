import HeavyWordExact2752
import HeavyContactSum2752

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

variable {R L : Type} [Fintype R] [Fintype L] (below : R → R → Fin 4 → Bool)
  (S : L → Finset (Fin 5)) (b : Read.Word) (h : ℕ)

theorem by_mask (g : Words.Mask → ℚ) :
    (∑ z : R, ∑ x ∈ feasible (R:=R) S b h, g (common below z b x)) =
      ∑ M, (physicalWords below S b h M : ℚ) * g M := by
  simp only [physicalWords,Nat.cast_sum,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun M z =>
    (((feasible (R:=R) S b h).filter fun x => common below z b x = M).card : ℚ) * g M)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (common below z b x))]
  refine sum_congr rfl fun M _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2

#print axioms by_mask
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
