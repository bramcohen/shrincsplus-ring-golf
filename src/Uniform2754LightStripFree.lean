import Uniform2754LightTraceCellPaid
import Uniform2754LightTraceTailOnly

/-! UNTESTED. High `k` terms with a zero wild count need no ceiling: the trace sum is zero, and the tail witness of the compact receipt exists with zero
ceilings. This specializes the existing tail lemma, so those `k` drop out of the ceiling requirements. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. A zero wild count at `10 <= k` gives a trace sum below any ceiling. -/
theorem traceSum_tail_free (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (hk : 10 ≤ k) (hb : 1 < b)
    (hw : d.wild b = 0) (bound : Nat) : traceSum q i k d b ≤ bound := by
  rw [traceSum_tail_zero q i k d b hk hb hw]
  exact Nat.zero_le _

/-- UNTESTED. The tail witness of the compact receipt for a zero wild count, with zero ceilings. -/
theorem tail_witness_of_zero_wild (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b bound : Nat) (hw : d.wild b = 0) :
    ∃ (ceilT : Nat → Nat) (capT : Nat),
      (d.wild b ≠ 0 → ∀ j, j < q+1-k → bareCell q i k d b j ≤ ceilT j) ∧
      (d.wild b ≠ 0 → sumTo ceilT (q+1-k) ≤ capT) ∧ d.wild b * capT ≤ bound :=
  ⟨fun _ => 0, 0, fun h => absurd hw h, fun h => absurd hw h, by rw [Nat.mul_zero]; exact Nat.zero_le _⟩

#print axioms traceSum_tail_free
#print axioms tail_witness_of_zero_wild
end Uniform2754.LightNumericBill
