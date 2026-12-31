import Uniform2752ScreenCensus
namespace Alias29.U2752.PairSelector
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false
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
theorem lookup : ∀ (l : Fin 4) (i : Fin 9) (n : Nat), n < (layer l.val).width - 1 →
  row l i + n < 580 ∧ entry (row l i + n) = 9 * (layer l.val).schedule i n ∧
   entry (row l i + n) < 256 := by
 decide +kernel
#print axioms lookup
end Alias29.U2752.PairSelector
