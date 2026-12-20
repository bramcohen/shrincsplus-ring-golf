import Uniform2754HighSourceOrderedEventOrdPremiumDirect
import Uniform2754HighSourceOrderedEventOrdPremiumExplore
import Uniform2754HighSourceOrderedEventOrdPremiumRequired

/-! The joint fee uses a disjoint sum of helper grids. No estimate on a
visit conditional on a Direct readout enters the equality. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE) (F : ℕ → ℚ)

def jointFee (S : Finset ↥R) : ℚ :=
  explore k (neededRoots k x a R S) (fun J => gridFee R J out S F) (46-a) a ∅ H

theorem joint_grid (ha : a+4 ≤ 46)
    (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (a + d.val))
    (S : Finset ↥R) :
    jointSlice k x a R H (endValue out (fun e => F (countC e))) S =
      jointFee k x a R H out F S := by
  let P := fun b : Bucket q => missing k x a R b = S
  let V : Bucket q → ℚ := endValue out (fun e => F (countC e))
  have hfee : ∀ J, boxValue J P V = gridFee R J out S F :=
    fun J => direct_grid k x a R J out ho S F
  unfold jointFee
  rw [← explore_value k _ _ P V hfee (46-a) a (by omega)]
  have e : (fun b : Bucket q => history H b ∧ missing k x a R b = S ∧ S ⊆ blockMask k x a R b) =
      fun b => history H b ∧ P b ∧ required k (neededRoots k x a R S) a ∅ b := by
    funext b
    by_cases hm : missing k x a R b = S
    · simp only [P,hm,missing_required k x a R ha S b hm]
    · simp [P,hm]
  unfold jointSlice boxValue
  exact congrArg (fun Q : Bucket q → Prop => avg (fun b => Masks.ind (Q b) * V b)) e

#print axioms joint_grid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
