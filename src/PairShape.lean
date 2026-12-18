import PairLeaves
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
def amount (x y : Bits) (r s : Fin 4) : ℕ :=
  let a := x.a ||| y.a
  let b := x.b ||| y.b
  let c := x.c ||| y.c
  let d := x.d ||| y.d
  if r=s then (a &&& b &&& c) % 511 + (a &&& d) % 511
  else if r.val/2=s.val/2 then (a &&& (x.c ||| y.d)) % 511 + (a &&& (y.c ||| x.d)) % 511
  else (x.b &&& x.c) % 511 + x.d % 511 + (y.b &&& y.c) % 511 + y.d % 511
theorem packed (x y : Word) (r s : Fin 4) :
    (∑ t : Rank, shapes x y (digitsOf 14 t.val) r s) = amount (bits x) (bits y) r s := by
  have toN (b : Bool) : b.toNat = if b=true then 1 else 0 := by cases b <;> rfl
  unfold shapes amount
  dsimp only
  by_cases eq : r=s <;> by_cases n : r.val/2=s.val/2 <;>
    simp only [eq,n,↓reduceIte,bits,por,pand,sum_add_distrib,←show ∀ f, (∑ r : Rank, (f (digitsOf 14 r.val) : Bool).toNat) = pack f (words 14) % 511 from countMask] <;>
    simp [toN,and_assoc]
theorem sumLeaves (x y : Bits) :
    (∑ r : Fin 4, ∑ s : Fin 4, (amount x y r s)^2) = 4 * score x y := by
  have h (a b c : ℕ) :
      (∑ r : Fin 4, ∑ s : Fin 4, (if r=s then a else if r.val/2=s.val/2 then b else c)^2)
      = 4 * (a^2 + b^2 + 2*c^2) := by
    simp only [Fin.sum_univ_four]
    change (a^2+b^2+c^2+c^2)+(b^2+a^2+c^2+c^2)+(c^2+c^2+a^2+b^2)+(c^2+c^2+b^2+a^2) = _
    ring
  unfold amount score
  dsimp only
  exact h _ _ _
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
