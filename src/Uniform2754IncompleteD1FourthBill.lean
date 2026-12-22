import Uniform2754IncompleteD1FourthState
import Uniform2754IncompleteD1JumpRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
set_option Elab.async false

private theorem scaleFourth (m v i : ℕ) (hi : i ≤ 28) :
    (m : ℚ) * (v / 2^(i+48)) = (m : ℚ) * v * 2^(28-i) / 2^76 := by
  rw [show (76:ℕ) = (28-i)+(i+48) by omega,pow_add (2:ℚ) (28-i) (i+48),
    ←mul_div_assoc,mul_comm ((2:ℚ)^(28-i)),mul_div_mul_right _ _ (by positivity)]

theorem fourthTermEq {r : Row} (hl : r.last = 4) (k i : ℕ) (hi : i ≤ 28) (a b : ℕ) :
    (mass r.lanes (jumpFields jumpTable r k) i : ℚ) *
      step rankPrice r r.last (payout (a,b)) (jumpOut r k i) =
    if k = a then (fourthTerm r.lanes k b (jumpPaidWord jumpTable r.width r.lanes k) i : ℚ) /
      2^76 else 0 := by
  rw [fourthPayout hl]
  by_cases same : k = a
  · subst a
    by_cases h : fourthLevel k i = b
    · simp only [fourthTerm,h,if_true,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        jumpFields]
      exact scaleFourth _ _ _ hi
    rw [if_neg (by simp [h] : (k,fourthLevel k i) ≠ (k,b)),mul_zero,mul_zero,
      if_pos rfl,fourthTerm,if_neg h,Nat.cast_zero,zero_div]
  rw [if_neg (by simp [same] : (k,fourthLevel k i) ≠ (a,b)),mul_zero,mul_zero,if_neg same]

theorem fourthEval {r : Row} (hl : r.last = 4) (hq : r.lanes ≤ 28) (z : ℕ × ℕ) :
    jumpMatrix r (unrestricted rankPrice r z (r.last-3)) =
      ((if z.1 ≤ r.lanes ∧ z.2 ≤ 1 then fourthTotal r.width r.lanes z.1 z.2 else 0 : ℕ) : ℚ)
        / 2^76 / r.lanes.factorial := by
  rcases z with ⟨a,b⟩
  rw [show r.last-3 = 1 by omega,unrestricted,Nat.sub_zero,unrestricted,jumpMatrix,matrixEval]
  apply congrArg (· / (r.lanes.factorial : ℚ))
  have eq (k) :
      (∑ i ∈ range (r.lanes+1), (mass r.lanes (jumpFields jumpTable r k) i : ℚ) *
        step rankPrice r r.last (payout (a,b)) (jumpOut r k i)) =
      if k = a then (fourthTotal r.width r.lanes k b : ℚ) / 2^76 else 0 := by
    rw [sum_congr rfl (fun i hi => fourthTermEq hl k i
      ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hq) a b)]
    split
    · rename_i h
      simp only [h,fourthTotal,foldNatSum,Nat.cast_sum,sum_div]
    · simp
  rw [sum_congr rfl (fun k _ => eq k)]
  by_cases hb : b ≤ 1
  · simp [hb,mem_range,ite_div]
  have hz (i) : fourthLevel a i ≠ b := by unfold fourthLevel; split <;> omega
  have zero : fourthTotal r.width r.lanes a b = 0 := by
    rw [fourthTotal,foldNatSum]
    apply sum_eq_zero
    intro i _
    rw [fourthTerm,if_neg (hz i)]
  simp [hb,mem_range,zero]

#print axioms fourthEval
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
