import RetainColdJoin2752

namespace RetainPacked2752.ColdJoin
open RetainBatch2752 Products
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Args := Nat × Nat × Nat × Bool × Bool × Nat × Nat

def original (u q : Nat) (fee : Tariff) : Args → Batch Key
  | (k,E,L,i,f,x,tx) => joined q fee (k+E+L) x tx (Selection.entries u q k E L i f)

structure Book (u q : Nat) (fee : Tariff) where
  read : Args → Batch Key
  ok : read = original u q fee

def empty (u q : Nat) (fee : Tariff) : Book u q fee :=
  ⟨original u q fee,rfl⟩

variable {u q : Nat} {fee : Tariff}

def put (b : Book u q fee) (a : Args) (xs : Batch Key)
    (h : original u q fee a = xs) : Book u q fee where
  read := fun k => if k=a then xs else b.read k
  ok := by
    funext k
    split
    · rename_i e
      rw [e,h]
    · rw [b.ok]

def choose (test : Args → Bool) (left right : Book u q fee) : Book u q fee where
  read := fun k => if test k then left.read k else right.read k
  ok := by simp only [left.ok, right.ok, ite_self]

def lookup (b : Book u q fee) (i f : Bool) (w : State) (E L : Nat) :=
  if q-(w.k+E+L) < 2 then 0 else
    value (readCold q {w with k := w.k+E+L}) (b.read (w.k,E,L,i,f,w.x,w.tx))

theorem lookup_eq (b : Book u q fee) (i f : Bool) (w : State) (E L : Nat) :
    lookup b i f w E L = Selection.bill (Selection.empty u q) fee i f w E L := by
  unfold lookup Selection.bill
  rw [b.ok, original, joined_eq]
  rfl

def cached (b : Book u q fee) (fst : Bool) : Price :=
  fun inc _ w => add (fun j => pay (lastWeight u q w j)
    (lookup b inc fst w (j%(q+1)) (j/(q+1)))) ((q+1)^2)

theorem cached_eq (b : Book u q fee) (ok : Cut.Free fee) (fst : Bool) :
    cached b fst = lastPrice u q (lanePrice q fee) fst := by
  rw [← Selection.price_eq (Selection.empty u q) fee ok fst]
  funext inc seen w
  simp only [cached, Selection.price, lookup_eq]

def score (b : Book u q fee) (xs ys : Batch Output) :=
  multiplier u q 7 * value (priceAt (unseen (cached b true))) xs +
    value (priceAt (cached b false)) ys

theorem score_eq (b : Book u q fee) (ok : Cut.Free fee) (xs ys : Batch Output) :
    score b xs ys = listScore u q fee xs ys := by
  simp only [score, cached_eq b ok, listScore]

end RetainPacked2752.ColdJoin
