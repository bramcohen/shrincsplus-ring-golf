import Uniform2754OrderedGapExpTail
import Uniform2754OrderedGapRouteWords
namespace Alias29.PairLite.Replay
open Alias29.Radix (encode extract field)
open Finset Uniform2754.Small.Packed Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

def sliceExp (word cut width : ℕ) :=
  strip word cut (width-cut) <<< (256*cut)

theorem sliceExp_pack (T : ℕ → ℕ) (n cut width : ℕ) (hw : width ≤ n)
    (fit : ∀ j < n, T j < base) :
    sliceExp (pack 256 T n) cut width =
    pack 256 (fun j => if j < cut then 0 else T j) width := by
  have e (j : ℕ) (hj : j < n) : limb base (pack 256 T n) j = T j := by
    rw [pack_eq,limb,←field]
    exact extract base (by decide +kernel) n T fit j hj
  rw [sliceExp,strip_eq,Nat.shiftLeft_eq,pow_mul]
  conv_rhs => rw [pack_eq]
  have first (a : ℕ) (h : a ≤ cut) :
      (∑ j ∈ range a, (if j < cut then 0 else T j) * (2^256)^j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [if_pos (lt_of_lt_of_le (mem_range.mp hj) h),zero_mul]
  by_cases le : width ≤ cut
  · rw [first _ le,Nat.sub_eq_zero_of_le le]
    simp [encode]
  have add : cut+(width-cut) = width := by omega
  conv_rhs => rw [←add,sum_range_add,first _ le_rfl,zero_add]
  rw [encode,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  rw [e _ (by omega),if_neg (by omega : ¬cut+j < cut),pow_add]
  change T (cut+j)*base^j*base^cut = T (cut+j)*(base^cut*base^j)
  rw [mul_assoc,mul_comm (base^j)]

#print axioms sliceExp_pack
end
end Alias29.PairLite.Replay
