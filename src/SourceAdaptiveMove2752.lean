import SourceFused2752
import SourceAdaptive2752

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

open RetainBatch2752 (adaptive adaptive_eq)

def fastChoose (n k : ℕ) := n.descFactorial k / k.factorial

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def fastSeeds (k : Fin 3) (q : ℕ) :=
  branch (fun i => fastChoose q i * (Event.width k-1)^(q-i))
    (fun i => if i = 0 then [] else deposit ⟨⟨i,0,0,0⟩,0,0,0⟩ 1) (q+1)

def fastThree (k : Fin 3) (q : ℕ) : Batch Marked :=
  let f := fun p xs => adaptive stateCode 23 (expand (fusedScatter shelf k q (stage p)) xs)
  f 4 (f 5 (f 6 (fastSeeds k q)))

theorem fastThree_eq (k : Fin 3) (q : ℕ) (F : Marked → ℕ) :
    value F (fastThree k q) = value F (fusedThree k q) := by
  simp only [fastThree, fusedThree, fastSeeds, fastChoose_eq, seeds,
    adaptive_eq, radix_eq, expand_eq]

def fastMove (k : Fin 3) (q : ℕ) : ℕ → Batch Marked → Batch Marked
  | 0, xs => xs
  | p+1, xs =>
    fastMove k q p (adaptive stateCode 23 (expand (fusedScatter shelf k q (stage p)) xs))

theorem fastMove_eq (T : Marked → ℕ) (k : Fin 3) (q p : ℕ) (xs : Batch Marked) :
    value T (fastMove k q p xs) = value (prefixNat shelf k q T p) xs := by
  induction p generalizing xs with
  | zero => rfl
  | succ p ih =>
    rw [fastMove,ih,adaptive_eq,expand_eq]
    refine congrArg (fun f => value f xs) ?_
    funext s
    rw [fusedScatter_eq,scatter_eq,prefixNat]

def fastMix (x : FourCounts) :=
  let (k,i,f,r) := x
  tabulateB (fun n => tabulateB (fun a =>
    emitB (k,n,r-n+a,i-a) (fastChoose r n * picks i i f a)) (i+1)) (r+1)

theorem fastMix_eq : fastMix = nextMix := by
  funext x
  rcases x with ⟨k,i,f,r⟩
  simp only [fastMix, nextMix, fastChoose_eq]

def fastColumns (q : ℕ) (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand fastMix
    (adaptive (countIndex 2) 16 (expand (firstMix q) xs)))

theorem fastColumns_eq (q : ℕ) (xs : Batch Marked) (F : FourCounts → ℕ) :
    value F (fastColumns q xs) = value F (columns q xs) := by
  simp only [fastColumns, columns, fastMix_eq, adaptive_eq, radix_eq, expand_eq]

#print axioms fastChoose_eq
#print axioms fastThree_eq
#print axioms fastMove_eq
#print axioms fastMix_eq
#print axioms fastColumns_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
