import Uniform2754IncompleteD1SliceValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum)
set_option Elab.async false

theorem slicedChecked {r : Row} {w b : ℕ} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (data : ℕ → ℕ)
    (ok : ∀ c ≤ r.lanes, sliceOK r w b c (data c) = true) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤ (slicedPrice r data z : ℚ) / 2^256 := by
  have fit (c : ℕ) (hc : c ≤ r.lanes) (i : ℕ) (hi : i ≤ r.lanes) :
      seedMass r c i < 2^w := by
    have ready := ok c hc
    simp only [sliceOK,Bool.and_eq_true] at ready
    refine runEntryFit last ready.1.1 ?_
    intro p hp
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),hp⟩
  refine (jumpAnchor hq hu short last z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [seedEq r w _ fit,slicedPrice,foldNatSum]
  refine le_trans ?_ (ceilDiv_bound _ (Nat.factorial_pos _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dateValue,seedRows,flatRangeSum,Nat.cast_sum]
  exact sum_le_sum (fun c hc => sliceValue last (ok c (Nat.le_of_lt_succ (mem_range.mp hc))) z)

#print axioms slicedChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
