import RetainFeeCache2752
import RetainColdLane2752
import RetainColdDigits62752

namespace RetainPacked2752.ColdClip
open RetainBatch2752 Products
open ColdJoin (Args Key readCold Request rate tariff tariff_eq)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def charges (u : Nat) (fee : Tariff) : Args → Batch Key
  | (k,E,L,i,f,x,tx) =>
    combine fee (k+E+L) x tx (Selection.entries u 6 k E L i f)

structure Profile (u : Nat) (fee : Tariff) where
  read : Args → Batch Key
  ok : read = charges u fee

def empty (u : Nat) (fee : Tariff) : Profile u fee := ⟨charges u fee,rfl⟩

variable {u : Nat} {fee : Tariff}

def put (b : Profile u fee) (a : Args) (xs : Batch Key)
    (h : charges u fee a = xs) : Profile u fee where
  read := fun k => if k=a then xs else b.read k
  ok := by
    funext k
    split
    · rename_i e
      rw [e,h]
    · rw [b.ok]

def choose (test : Args → Bool) (left right : Profile u fee) : Profile u fee where
  read := fun k => if test k then left.read k else right.read k
  ok := by simp only [left.ok, right.ok, ite_self]

theorem price_check (data : Batch Request) (h : PriceCache.Valid (rate fee) data)
    (k E L : Nat) (i f : Bool) (x tx : Nat) (ys : Batch Selection.Key) (zs : Batch Key)
    (sel : Selection.entries u 6 k E L i f = ys)
    (computed : combine (tariff fee data) (k+E+L) x tx ys = zs) :
    charges u fee (k,E,L,i,f,x,tx) = zs := by
  rw [tariff_eq fee data h] at computed
  rw [charges, sel]
  exact computed

def cost (b : Profile u fee) (i f : Bool) (w : State) (E L : Nat) :=
  if 6-(w.k+E+L) < 2 then 0 else
    value (readCold 6 {w with k := w.k+E+L}) (b.read (w.k,E,L,i,f,w.x,w.tx))

theorem cost_eq (b : Profile u fee) (i f : Bool) (w : State) (E L : Nat) :
    cost b i f w E L = Selection.bill (Selection.empty u 6) fee i f w E L := by
  unfold cost Selection.bill
  rw [b.ok, charges, combine_eq checked]
  rfl

def cached (b : Profile u fee) (fst : Bool) : Price :=
  fun inc _ w => add (fun j => pay (lastWeight u 6 w j)
    (cost b inc fst w (j%7) (j/7))) 49

theorem cached_eq (b : Profile u fee) (ok : Cut.Free fee) (fst : Bool) :
    cached b fst = lastPrice u 6 (lanePrice 6 fee) fst := by
  rw [← Selection.price_eq (Selection.empty u 6) fee ok fst]
  funext inc seen w
  simp only [cached, Selection.price, cost_eq]
  <;> rfl

def score (b : Profile u fee) (xs ys : Batch Output) :=
  multiplier u 6 7 * value (priceAt (unseen (cached b true))) xs +
    value (priceAt (cached b false)) ys

theorem score_eq (b : Profile u fee) (ok : Cut.Free fee) (xs ys : Batch Output) :
    score b xs ys = listScore u 6 fee xs ys := by
  simp only [score, cached_eq b ok, listScore]

end RetainPacked2752.ColdClip
