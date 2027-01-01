import Alias29CoverBits

/-! # Compact shortest-path DP replacing `Uniform2754ChainPrefixProofOpenWeighted` (C3)

Computes `steps : ℤ → ℕ` on `0..2048` by a single bottom-up dynamic program over the
`22` directed tile edges incident to each right endpoint `r ∈ 1..2048`, achieving
`steps 0 = 0`, `steps 2048 = 4`, and `min_{1 ≤ g ≤ 6, y ≤ 2048 - g} (steps y + steps (2048 - y - g)) = 16`,
with zero embedded table literals.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges.Weighted
open Short2755.Primary.RootGame.Alias29.Reentry

set_option maxHeartbeats 120000000
set_option maxRecDepth 50000

private def incBuckets : Array (List (ℕ × ℕ)) :=
  (List.range 11).foldl (fun acc i =>
    let w := if i = 10 then 1 else 2
    (List.range (2 ^ i + 1)).foldl (fun acc x =>
      let l1 := (Cover.L 11 i (x : ℤ)).toNat
      let r1 := (Cover.R 11 i (x : ℤ)).toNat
      let acc :=
        if l1 < r1 then
          let a1 := if l1 ≤ 6 then 0 else l1 - 6
          acc.modify r1 (fun es => (a1, w) :: es)
        else acc
      let l2 := 2048 - r1
      let r2 := 2048 - l1
      if l2 < r2 then
        let a2 := if l2 ≤ 6 then 0 else l2 - 6
        acc.modify r2 (fun es => (a2, w) :: es)
      else acc) acc) (Array.replicate 2049 [])

private def minOverRange (arr : Array ℕ) (a r w best : ℕ) : ℕ :=
  (List.range (r - a)).foldl (fun b d => min b (arr.getD (a + d) 0 + w)) best

private def stepsArr : Array ℕ :=
  let inc := incBuckets
  (List.range 2048).foldl (fun arr idx =>
    let r := idx + 1
    let es := inc.getD r []
    let best := es.foldl (fun b e => minOverRange arr e.1 r e.2 b) 1000000
    arr.push best) #[0]

def steps (z : ℤ) : ℕ := stepsArr.getD z.toNat 0

def hop (i : ℕ) (l r : ℤ) : Prop :=
  let a := max 0 (l - 6)
  ∀ d < (r - a).toNat, steps r ≤ steps (a + d) + (if i = 10 then 1 else 2)

instance (i : ℕ) (l r : ℤ) : Decidable (hop i l r) := by
  unfold hop
  dsimp only
  infer_instance

theorem bothHops : ∀ i < 11, ∀ x ≤ (2 ^ i : ℕ),
    hop i (Cover.L 11 i x) (Cover.R 11 i x) ∧
    hop i (2048 - Cover.R 11 i x) (2048 - Cover.L 11 i x) := by
  decide +kernel

theorem endCost : ∀ g : ℕ, g ≤ 6 → 0 < g → ∀ y ≤ 2048 - g,
    16 ≤ steps y + steps (2048 - (y : ℤ) - g) := by
  decide +kernel

#print axioms bothHops
#print axioms endCost
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges.Weighted
