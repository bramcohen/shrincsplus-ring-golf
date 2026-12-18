import Uniform2754PairedLowCarry
import Uniform2754PairedLowCut
namespace Alias29.PairLite.Tape.P1
theorem carryEq {q : ℕ} {B : Rates} {V : ℕ} (h : wideTest q B V = true) :
    carry q B V = B := by
  funext w f k x y z
  unfold carry
  split
  · rename_i p
    rcases p with ⟨rfl,hf,hk,rfl,rfl,rfl⟩
    have a := List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (of_decide_eq_true (List.all_eq_true.mp a f (List.mem_range.mpr hf))).symm
  rfl
theorem packedEq {q D m V : ℕ} {B : Rates} {C : Columns}
    (e : B = sparseRoll registered 16 q D m)
    (h : ∀ x : Fin 9, test (joinedStep 16 (10-m) q D B) C x.val 1 = true)
    (w : wideTest q (joinedStep 16 (10-m) q D B) V = true) :
    packed q (joinedStep 16 (10-m) q D B) C V = sparseRoll registered 16 q D (m+1) := by
  rw [packed,memoEq,checkLookup h,carryEq w,joinedStepEq,e,sparseRollEq,sparseRollEq,roll]
#print axioms packedEq
end Alias29.PairLite.Tape.P1
