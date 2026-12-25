import Uniform2752ScreenCensus

/-! §3.4. A shared byte table for the nine absorbing chains.
Each entry is nine times the selected slot. Shifting left by three
gives the 72-byte stride. HT0 and HT2 share one bank, HT1 and HT3
the other. Within each bank, the four delay-zero rows are shifted
windows into a single periodic run. The five delayed rows follow. -/

namespace Alias29.U2752.PairSelector
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

/-- A bank for `w` steps has `w+5` ordinary entries and five rows
of length `w`. Five is the largest initial offset in the first tier. -/
def bank (r : Row) (j : Nat) : Nat :=
  let w := r.width - 1
  if j < w + 5 then j % r.pairs
  else
    let k := j - (w + 5)
    r.schedule (Fin.ofNat 9 (4 + k / w)) (k % w)

def row (l : Fin 4) (i : Fin 9) : Nat :=
  let r := layer l.val
  let w := r.width - 1
  let start := if l.val % 2 = 0 then 0 else 323
  start + if i.val < 4 then r.offset i else w + 5 + (i.val - 4) * w

def entry (j : Nat) : Nat :=
  9 * (if j < 323 then bank (layer 0) j else bank (layer 1) (j - 323))

def data : List (BitVec 8) :=
  (List.range 580).map (fun j => BitVec.ofNat 8 (entry j))

theorem size : data.length = 580 := by simp [data]

/-- The two banks use 323 and 257 bytes. Check the address, the
untruncated payload and the byte bound at every legal depth. -/
theorem lookup : ∀ (l : Fin 4) (i : Fin 9) (n : Nat), n < (layer l.val).width - 1 →
    row l i + n < 580 ∧ entry (row l i + n) = 9 * (layer l.val).schedule i n ∧
      entry (row l i + n) < 256 := by
  decide +kernel

theorem read (j : Nat) (hj : j < 580) :
    data[j]'(by rw [size]; exact hj) = BitVec.ofNat 8 (entry j) := by
  simp only [data, List.getElem_map, List.getElem_range]

#print axioms size
#print axioms lookup
#print axioms read
end Alias29.U2752.PairSelector
