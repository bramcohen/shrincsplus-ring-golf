import Uniform2754LateWeightedTargets

/-! # Compact zero-table rank tables replacing `Uniform2754LateWeightedTable{0,1,2,8}` (C4b)

Computes `table0`, `table1`, `table2`, `table8` directly from `choices b` and `fastBelow b z m`
at runtime with zero embedded table literals, proving `checked{0,1,2,8}` via `decide +kernel`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Rank

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 5000000

private def compressRuns : List Nat → List (Nat × Nat)
  | [] => []
  | w :: rest =>
    match compressRuns rest with
    | (c, w') :: tl => if w == w' then (c + 1, w') :: tl else (1, w) :: (c, w') :: tl
    | [] => [(1, w)]

private def packRow (b z : Nat) : Nat :=
  (List.range 16).foldl (fun acc m => acc + (fastBelow b z m <<< (16 * m))) 0

private def buildRankTable (b : Nat) : List Target :=
  (compressRuns (choices b)).map fun (c, z) => ⟨c, z, packRow b z⟩

def table0 : List Target := buildRankTable 0
theorem checked0 : checkTable 0 table0 = true := by decide +kernel

def table1 : List Target := buildRankTable 1
theorem checked1 : checkTable 1 table1 = true := by decide +kernel

def table2 : List Target := buildRankTable 2
theorem checked2 : checkTable 2 table2 = true := by decide +kernel

def table8 : List Target := buildRankTable 8
theorem checked8 : checkTable 8 table8 = true := by decide +kernel

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked8
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
