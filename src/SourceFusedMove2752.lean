import SourceBinomialScan2752
import SourceWidthShare2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

def fusedThree (k : Fin 3) (q : ℕ) : Batch Marked :=
  let f := fun p xs => RetainBatch2752.radix stateCode 23
    (expand (fusedScatter shelf k q (stage p)) xs)
  f 4 (f 5 (f 6 (seeds k q)))

theorem fusedThree_eq (k : Fin 3) (q : ℕ) (F : Marked → ℕ) :
    value F (fusedThree k q) = value F (startThree k q) := by
  simp only [fusedThree, startThree, radix_eq, expand_eq, fusedScatter_eq]

def fusedMove (k : Fin 3) (q : ℕ) : ℕ → Batch Marked → Batch Marked
  | 0, xs => xs
  | p+1, xs =>
    fusedMove k q p
      (RetainBatch2752.radix stateCode 23 (expand (fusedScatter shelf k q (stage p)) xs))

theorem fusedMove_eq (T : Marked → ℕ) (k : Fin 3) (q p : ℕ) (xs : Batch Marked) :
    value T (fusedMove k q p xs) = value (prefixNat shelf k q T p) xs := by
  induction p generalizing xs with
  | zero => rfl
  | succ p ih =>
    rw [fusedMove,ih,radix_eq,expand_eq]
    refine congrArg (fun f => value f xs) ?_
    funext s
    rw [fusedScatter_eq,scatter_eq,prefixNat]

#print axioms fusedThree_eq
#print axioms fusedMove_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
