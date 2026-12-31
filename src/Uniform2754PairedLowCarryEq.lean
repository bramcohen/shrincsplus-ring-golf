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
end Alias29.PairLite.Tape.P1
