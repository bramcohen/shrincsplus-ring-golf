import Uniform2754HighSourceOrbitFirstBudget
import Uniform2754HighSourceOrbitFirstContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Direct
def body (k : Fin 3) (n j : ℕ) := commonPrice k n *
    ((∑ m, occurrenceCost (Return.OrbitBill.completeClass j 11 le_rfl m) k n) +
     (∑ i, occurrenceCost (lengthEvent j i) k n))

theorem line (k : Fin 3) (n j : ℕ) (a : Active k n)
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    commonPrice k n * occurrenceCost (deepAt j) k n ≤ body k n j + 1/2^20 := by
  rw [Return.OrbitBill.exactClasses k n j 11 le_rfl,body,mul_add,mul_add,add_assoc]
  exact add_le_add_right (gapPrice a lo hi early) _

theorem activeRange : ∀ k : Fin 3, ∀ i : Fin 98, Active k (i.val+1) → i.val+1 ≤ 73 := by
  unfold Active
  decide +kernel

def shortBill (k : Fin 3) (n : ℕ) :=
  ∑ j : Fin 44, if j.val < 26 then body k n j.val + 1/2^20 else 0

theorem activeLine (k : Fin 3) (i : ℕ) (li : i < 98) (a : Active k (i+1)) :
    weighted HighSource.before k (i+1) ≤ shortBill k (i+1) := by
  have h := activeRange k ⟨i,li⟩ a
  rw [weighted,if_pos a,HighSource.before,mul_sum,shortBill]
  apply sum_le_sum
  intro j _
  split
  · exact line _ _ _ a a.1 h (by assumption)
  rw [mul_zero]

theorem directBill (slip : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) →
      shortBill k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 + slip k i)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤ (1529268/1000:ℚ)/10^6 := by
  refine le_trans (revised slip ?_ late enough) (div_le_div_of_nonneg_right upper (by positivity))
  intro k i li a
  exact (activeLine _ _ li a).trans (early k i li a)
#print axioms directBill
end Direct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
