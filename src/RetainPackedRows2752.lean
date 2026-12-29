import RetainPackedWalk2752
import RetainPackedRank2752

namespace RetainPacked2752
set_option autoImplicit false
set_option exponentiation.threshold 65536

/-- One vector per total arrival count. Its entries are already the
sum of all contributions to this row, indexed by the early count. -/
def rowBill (u b k n : Nat) (i j : Bool) (V : Nat → Nat) (h : Bool) (t : Fin 4) :=
  if n ≤ 5 then
    add (fun e => pay (V e) (directLane u b k e (n-e) i j h t)) (n+1)
  else
    add (fun e => pay (V e) (matrix true u b e (n-e) i j h t.val)) (n+1) *
      stretch b k

def rowCost (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) (F : Price) :=
  let part := fun h => tags (fun t => tagCost q (w.k+n) w (F h true) t
    (rowBill u b w.k n i j V h t))
  (den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)) * (part true + part false)

def splitCost (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) (F : Price) :=
  rowCost u b q n w i j (fun e => V e % 2^590) F +
    2^590 * rowCost u b q n w i j (fun e => V e / 2^590) F

end RetainPacked2752
