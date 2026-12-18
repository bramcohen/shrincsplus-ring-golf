import Uniform2754HighSourceOrbitBoundary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem tripleSum (f : List Cover.Tile → ℚ) :
    (∑ g ∈ Cover.triples.toFinset,f g) = collect 0 (fun s => f (stones s)) := by
  rw [show Cover.triples.toFinset={stones .full,stones .left,stones .right} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rfl

variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
    (y : Ticket)

def folded (x : Bucket 3) :=
  collect 0 (fun s => avg (fun b => due s k y i hn hi b x))

theorem fullCost :
    (∑ g ∈ Cover.triples.toFinset,roleQuote k y i n hi g) =
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) := by
  have h (s : Shape) : roleQuote k y i n hi (stones s) =
      (n.descFactorial 3:ℚ)*avg (fun x => avg (fun b => due s k y i hn hi b x)) := by
    rw [costEq s k y i hn hi,Paired.swapAvg]
  rw [tripleSum]
  unfold folded collect
  simp only [if_true,h]
  rw [avgPlus,avgPlus,mul_add,mul_add]

theorem physicalThree {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun target => (n.descFactorial 3:ℚ)*avg (folded k i hn hi target)) := by
  refine (canonicalThree k i hi hh lo).trans_eq ?_
  apply congrArg (Load.unitCap k * ·)
  exact congrArg avg (funext fun target => fullCost k i hn hi target)
#print axioms physicalThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
