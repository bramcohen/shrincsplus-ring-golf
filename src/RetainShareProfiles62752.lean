import RetainReadScore62752

namespace RetainPacked2752.ColdClip
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- At block seven the starting count in the mask formula is zero at every width. -/
theorem entries_width (u q k E L : Nat) (i f : Bool) :
    Selection.entries u q k E L i f = Selection.entries 16 q k E L i f := by
  rfl

theorem charges_width (u : Nat) (fee : Tariff) :
    charges u fee = charges 16 fee := by
  funext a
  rcases a with ⟨k,E,L,i,f,x,t⟩
  rw [charges, charges, entries_width u]

/-- A miss at another width still uses the proven fallback calculation. -/
def share {fee : Tariff} (u : Nat) (b : Profile 16 fee) : Profile u fee :=
  ⟨b.read,b.ok.trans (charges_width u fee).symm⟩

theorem price_width (u : Nat) (read : Rows) (fst : Bool) :
    price u read fst = price 16 read fst := by
  rfl

theorem score_shared {fee : Tariff} (u : Nat) (b : Profile 16 fee)
    (xs ys : RetainBatch2752.Batch Output) :
    score (share u b) xs ys =
      Products.multiplier u 6 7 * RetainBatch2752.value (price 16 b.read true) xs +
        RetainBatch2752.value (price 16 b.read false) ys := by
  rw [score_read, price_width u, price_width u]
  rfl

end RetainPacked2752.ColdClip
