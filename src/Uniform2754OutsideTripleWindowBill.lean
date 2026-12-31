import Uniform2754OutsideTripleWindowDirect
import Uniform2754OutsideTripleSparsePoint
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleResidualGate
import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Tensor Repair Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}
theorem unionCost {X I : Type} [Fintype X] [Fintype I] (P A : X → Prop) (B : I → X → Prop)
  (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (cover : ∀ x,P x → W x=1 ∧ (A x ∨ ∃ i,B i x)) :
  (∑ x,Masks.ind (P x)) ≤ (∑ x, if A x then W x else 0) +
   ∑ i,∑ x,if B i x then W x else 0 := by
 rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset X)),←sum_add_distrib]
 apply sum_le_sum
 intro x _
 have b (i : I) (_ : i ∈ univ) : 0 ≤ if B i x then W x else 0 := ite_nonneg (nn _) le_rfl
 unfold Masks.ind
 split
 · rename_i h
   obtain ⟨u,a|⟨i,bi⟩⟩ := cover x h
   · exact le_trans (le_of_eq (by rw [if_pos a,u])) (le_add_of_nonneg_right (sum_nonneg b))
   refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg (nn _) le_rfl))
   exact le_trans (le_of_eq (by rw [if_pos bi,u])) (single_le_sum b (mem_univ i))
 exact add_nonneg (ite_nonneg (nn _) le_rfl) (sum_nonneg b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
