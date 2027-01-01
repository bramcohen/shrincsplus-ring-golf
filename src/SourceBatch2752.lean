import SourceScatter2752
import SourceRoots2752

/-! SourceLean2752.md, Prefix with no rounding of intermediate states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
namespace FoldFees
open RetainBatch2752 (Batch value expand expand_eq radix_eq)
open Radius.Reuse.Later.Walk2752.Source2752 (widthTotal)

/-! SourceLean2752.md, Sparse direct evaluation shared over all four positions. -/

def stateCode (s : Marked) : ℕ :=
  let counts := ((s.base.lit*32+s.base.one)*32+s.base.two)*32+s.base.three
  ((counts*2+s.one)*2+s.two)*2+s.three

def move (P : Shelf) (k : Fin 3) (q : ℕ) : ℕ → Batch Marked → Batch Marked
  | 0, xs => xs
  | p+1, xs =>
    move P k q p (RetainBatch2752.radix stateCode 23 (expand (scatter P k q (stage p)) xs))

theorem move_eq (T : Marked → ℕ) (P : Shelf) (k : Fin 3) (q p : ℕ) (xs : Batch Marked) :
    value T (move P k q p xs) = value (prefixNat P k q T p) xs := by
  induction p generalizing xs with
  | zero => rfl
  | succ p ih =>
    rw [move,ih,radix_eq,expand_eq]
    refine congrArg (fun f => value f xs) ?_
    funext s
    rw [scatter_eq,prefixNat]

def seeds (k : Fin 3) (q : ℕ) :=
  branch (fun i => q.choose i * (Event.width k-1)^(q-i))
    (fun i => if i = 0 then [] else deposit ⟨⟨i,0,0,0⟩,0,0,0⟩ 1) (q+1)

def shared (k : Fin 3) (q : ℕ) := move shelf k q 7 (seeds k q)

theorem shared_eq (k : Fin 3) (q : ℕ) (d : Fin 4) :
    value (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d) (shared k q) =
      rootNat k q d := by
  rw [shared,move_eq,seeds,branch_eq,rootNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = 0
  · simp [e,value]
  · simp only [if_neg e,deposit_eq,one_mul,mul_assoc]

def sharedTop (t : Fin 28) (k : Fin 3) :=
  let q := t.val+1
  let xs := shared k q
  widthTotal t k (∑ d : Fin 4,
    value (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d) xs)

theorem sharedTop_eq (t : Fin 28) (k : Fin 3) : sharedTop t k = topNat t k := by
  simp only [sharedTop,shared_eq,topNat]

#print axioms move_eq
#print axioms shared_eq
#print axioms sharedTop_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
