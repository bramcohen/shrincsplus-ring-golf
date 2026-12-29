import RetainColdProfiles62752

namespace RetainPacked2752.ColdClip
open RetainBatch2752
set_option autoImplicit false

variable {u : Nat} {fee : Tariff}

/-- Evaluate empty selectors without constructing a separate profile at every state. -/
def fromCatalog (book : Selection.Catalog u 6) (rates : Tariff) : Profile u rates where
  read := fun (k,E,L,i,f,x,t) =>
    combine rates (k+E+L) x t (book.get k E L i f)
  ok := by
    funext a
    rcases a with ⟨k,E,L,i,f,x,t⟩
    rw [charges,book.ok]

theorem sufficient (b : Profile u fee) (ok : Cut.Free fee) (xs ys : Batch Output)
    (n : Nat) (le : score b xs ys ≤ n) (other : ColdJoin.Book u 6 fee) :
    ColdJoin.score other xs ys ≤ n := by
  rw [ColdJoin.score_eq other ok, ← score_eq b ok]
  exact le

end RetainPacked2752.ColdClip
