import Mathlib.Data.List.Sort
import Uniform2754LateWeightedRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def arranged (v : Node) : Node :=
  {v with marks := ⟨v.marks.active.insertionSort (· ≤ ·),v.marks.retired.insertionSort (· ≤ ·)⟩}

def walks (b : Nat) : Nat → List Node
  | 0 => [{}]
  | d+1 => (walks b d).flatMap fun v => (v.next b d).map arranged

theorem arranged_eq (v : Node) : arranged v = v.arrange := by
  unfold arranged Node.arrange Marks.sort
  rw [List.mergeSort_eq_insertionSort,List.mergeSort_eq_insertionSort]

theorem walks_eq (b d : ℕ) : walks b d = layer b d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [walks,layer,ih,show arranged = Node.arrange from funext arranged_eq]

#print axioms walks_eq
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
