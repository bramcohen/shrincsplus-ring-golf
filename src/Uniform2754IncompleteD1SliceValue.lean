import Uniform2754IncompleteD1PackedSlice
import Uniform2754IncompleteD1PackedFit
import Uniform2754IncompleteD1PackedEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem binValue (w : ℕ) (ys : List PackedRow) (z : ℕ × ℕ) :
    dateValue 0 w (payout z) ys ≤ (binTotal w (binIndex z) ys : ℚ) := by
  induction ys with
  | nil => simp [dateValue,binTotal]
  | cons p ps ih =>
    simp only [dateValue,binTotal,List.map_cons,List.sum_cons,Nat.cast_add,PackedRow.rootEq] at ih ⊢
    apply add_le_add _ ih
    by_cases h : finalClass (masked p.state {}) = z
    · have eq : packedIndex p = binIndex z := congrArg binIndex h
      simp [payout,h,eq]
    simp only [payout,if_neg h,mul_zero]
    exact Nat.cast_nonneg _

theorem sliceValue {r : Row} {w b c data : ℕ} (last : 4 ≤ r.last)
    (ok : sliceOK r w b c data = true) (z : ℕ × ℕ) :
    dateValue 0 w (unrestricted rankPrice r z (r.last-3)) (sliceRows r c) ≤
      (digit 384 (binIndex z) data : ℚ) := by
  rw [←sliceField ok]
  simp only [sliceOK,Bool.and_eq_true] at ok
  have le := runRowsLe z (by omega) ok.1.1
  have phase : runPhase r (r.last-3) = 0 := by
    unfold runPhase
    split <;> omega
  rw [phase] at le
  exact le.trans (binValue _ _ _)

#print axioms sliceValue
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
