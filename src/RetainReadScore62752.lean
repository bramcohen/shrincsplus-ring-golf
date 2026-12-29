import RetainFallback2752

namespace RetainPacked2752.ColdClip
open RetainBatch2752
open ColdJoin (Args Key readCold)
set_option autoImplicit false

abbrev Rows := Args → Batch Key

def price (u : Nat) (read : Rows) (fst : Bool) : Output → Nat
  | (i,w) => add (fun j =>
      let E := j%7
      let L := j/7
      let c := w.k+E+L
      if 6-c < 2 then 0 else
        pay (lastWeight u 6 w j)
          (value (readCold 6 {w with k := c}) (read (w.k,E,L,i,fst,w.x,w.tx)))) 49

theorem price_eq {u : Nat} {fee : Tariff} (b : Profile u fee) (fst : Bool) :
    price u b.read fst = priceAt (cached b fst) := by
  funext x
  rcases x with ⟨i,w⟩
  simp only [price, priceAt, cached, cost]
  congr 1
  funext j
  split
  · simp [pay]
  · rfl

theorem score_read {u : Nat} {fee : Tariff} (b : Profile u fee) (xs ys : Batch Output) :
    score b xs ys =
      Products.multiplier u 6 7 * value (price u b.read true) xs + value (price u b.read false) ys := by
  rw [price_eq, price_eq]
  rfl

end RetainPacked2752.ColdClip
