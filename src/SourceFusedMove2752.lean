import SourceBinomial2752
import SourceScatter2752
import SourceWidthShare2752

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

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem exchange3 (D A B N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ t ∈ range D, ∑ u ∈ range A, ∑ v ∈ range B, ∑ z ∈ range N, f t u v z) =
      ∑ u ∈ range A, ∑ v ∈ range B, ∑ z ∈ range N, ∑ t ∈ range D, f t u v z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prefix_fold (A B n q r d : ℕ) (hn : n ≤ q) (G : ℕ → ℕ) :
    (∑ t ∈ range (A+B+n+1), prefixDigit A B n q r d t * G t) =
      scanNat A 4 (fun u => scanNat B 2 (fun v => freeNat n q r d (fun z => G (u+v+z)))) := by
  simp only [prefixDigit_eq A B n q r d _ hn, binomialPoly, finsetSum_coeff,
    coeff_C_mul, coeff_X_pow, Finset.sum_mul, scanNat, freeNat, Finset.mul_sum]
  rw [exchange3]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun z hz => ?_
  simp only [mem_range] at hu hv hz
  rw [Finset.sum_eq_single_of_mem (u+v+z) (mem_range.mpr (by omega))]
  · simp only [if_pos rfl, chooseWeight, mul_one, mul_assoc]
  · intro t _ ht
    simp [ht, Ne.symm ht]

def fusedScatter (P : Shelf) (k : Fin 3) (q : ℕ) (b : Fin 11) (s : Marked) :=
  let A := s.three
  let B := s.base.three - s.three
  let n := q-s.base.size
  let r := ratio k b
  let M := prefixDigit A B n q r.1 r.2
  dualBatch s.base.two s.two fun i p =>
    branch M (fun t => scatterPair P k b s (i+t) i p) (A+B+n+1)

theorem fusedScatter_eq (F : Marked → ℕ) (P : Shelf) (k : Fin 3) (q : ℕ) (b : Fin 11)
    (s : Marked) :
    value F (fusedScatter P k q b s) = value F (scatter P k q b s) := by
  simp only [fusedScatter, dualBatch_eq, branch_eq, scatterPair_eq, scatter_eq, planNat]
  have hv (i p : ℕ) := prefix_fold s.three (s.base.three-s.three)
    (q-s.base.size) q (ratio k b).1 (ratio k b).2 (Nat.sub_le q s.base.size)
      (fun t => pairNat P k b s F (i+t) i p)
  simp only [hv, dualNat]
  simp only [Nat.add_assoc]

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

end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
