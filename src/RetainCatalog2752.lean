import RetainCut2752
import RetainSelected2752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option autoImplicit false

structure Catalog (u q : Nat) where
  get : Nat → Nat → Nat → Bool → Bool → Batch Key
  ok : get = entries u q

def empty (u q : Nat) : Catalog u q := ⟨entries u q,rfl⟩

variable {u q : Nat}

def put (book : Catalog u q) (k E L : Nat) (x y z : Batch Key)
    (hx : entries u q k E L false false = x)
    (hy : entries u q k E L true false = y)
    (hz : entries u q k E L false true = z) : Catalog u q where
  get := fun a b c inc fst =>
    if a=k ∧ b=E ∧ c=L then
      if fst then (if inc then book.get a b c inc fst else z) else if inc then y else x
    else book.get a b c inc fst
  ok := by
    funext a b c inc fst
    split
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      cases inc <;> cases fst <;> simp [hx, hy, hz, book.ok]
    · rw [book.ok]

def bill (book : Catalog u q) (fee : Tariff) (inc fst : Bool) (w : State) (E L : Nat) :=
  if q-(w.k+E+L) < 2 then 0 else
    value (quote (lanePrice q fee) w E L) (book.get w.k E L inc fst)

theorem bill_eq (book : Catalog u q) (fee : Tariff) (ok : Cut.Free fee)
    (inc fst : Bool) (w : State) (E L : Nat) :
    bill book fee inc fst w E L =
      tags (fun d => lastRow u q (lanePrice q fee) d inc fst w E L) := by
  unfold bill
  split
  · rename_i small
    simp only [tags, Cut.row_zero u q fee ok w E L small, Nat.zero_add]
  · rw [book.ok, entries_eq]

def price (book : Catalog u q) (fee : Tariff) (fst : Bool) : Price :=
  fun inc _ w => add (fun j => pay (lastWeight u q w j)
    (bill book fee inc fst w (j%(q+1)) (j/(q+1)))) ((q+1)^2)

theorem price_eq (book : Catalog u q) (fee : Tariff) (ok : Cut.Free fee) (fst : Bool) :
    price book fee fst = lastPrice u q (lanePrice q fee) fst := by
  funext inc seen w
  simp only [price, bill_eq book fee ok, lastPrice]

end RetainPacked2752.Selection
