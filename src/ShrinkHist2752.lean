import Uniform2754ChainRimFlat
import Mathlib.Tactic.Eval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Contacts Paths Paired

def buildHistogram (u b n s m : Nat) : Nat × Nat × Nat :=
  let mask : Masks.Mask := fun i => Nat.testBit s i.val
  let next := fun (state : List Nat × Nat × Nat × Nat) (i : Nat) =>
    let (seen,bins,rows,freq) := state
    if h : i < radix b then
      let p := quickProfile u b n (testRank b ⟨i,h⟩ mask)
      let w := p.left.stay + (p.left.follow <<< 20) + (p.mid.stay <<< 40) +
        (p.mid.follow <<< 60) + (p.right.stay <<< 80) + (p.right.follow <<< 100)
      let j := seen.idxOf w
      let fresh := j == seen.length
      (if fresh then seen ++ [w] else seen,
       bins + (j <<< (11*i)), if fresh then rows + (w <<< (120*j)) else rows,
       freq + (1 <<< (11*j)))
    else state
  ((List.range m).foldl next ([],0,0,0)).2

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
