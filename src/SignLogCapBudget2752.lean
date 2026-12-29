import SignLogOfferSupply2752

/-! The arithmetic side of the lower search budget: the ceilings in
`work l` are the frame capacities summed in the three ways that the
search potential uses them, and the linear allowance of 300 cycles per
record together with 35 cycles per offer for the root resume fits the
764 cycles per record. See docs/reduction/SignLogCapSearch2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.Offers
open Attached (Layer)
open LowerFrames (count length)
open LogHeap (capacity)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Per-record linear allowance of the search. -/
def linear : Nat := 300

/-- The resume from a retried offer back to the next offer. -/
def resumeCost : Nat := 35

/-- Sum of `f j` over the nonroot frames `2 ≤ j < count l`. -/
def overFrames (l : Layer) (f : Nat → Nat) : Nat :=
  ((List.range' 2 (count l - 2)).map f).sum

/-- Sum of `f q` over the sibling pairs `(2q, 2q+1)` with `1 ≤ q < count l / 2`. -/
def overPairs (l : Layer) (f : Nat → Nat) : Nat :=
  ((List.range' 1 (count l / 2 - 1)).map f).sum

theorem records_sum (l : Layer) : overFrames l (capacity l) = totalRecords l := by
  cases l <;> decide +kernel

theorem squares_sum (l : Layer) :
    overPairs l (fun q => capacity l (2*q) ^ 2) = squares l := by
  cases l <;> decide +kernel

theorem siblings (l : Layer) (q : Nat) (lo : 1 ≤ q) (hi : q < count l / 2) :
    capacity l (2*q+1) = capacity l (2*q) := by
  have : ∀ q : Fin (count l / 2), 1 ≤ q.val → capacity l (2*q.val+1) = capacity l (2*q.val) := by
    cases l <;> decide +kernel
  exact this ⟨q,hi⟩ lo

theorem fits (l : Layer) :
    linear * totalRecords l + resumeCost * credit l + 40 + setupCost l ≤ 764 * totalRecords l := by
  cases l <;> decide +kernel

/-- The root pair is the first sibling pair. -/
theorem squares_split (l : Layer) :
    squares l = capacity l 2 ^ 2 + overPairs l (fun q => if q = 1 then 0 else capacity l (2*q) ^ 2) := by
  cases l <;> decide +kernel

#print axioms records_sum
#print axioms squares_sum
#print axioms siblings
#print axioms fits
#print axioms squares_split
end Alias29.U2752.SignerLog.Scan.Offers
