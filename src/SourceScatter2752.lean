import SourcePrefix2752
import RetainRadix2752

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
open RetainBatch2752 (Batch value scale scale_eq append_eq)

def weigh (w : ℕ) (xs : Batch Marked) : Batch Marked :=
  if w = 0 then [] else scale w xs

def branch (w : ℕ → ℕ) (f : ℕ → Batch Marked) : ℕ → Batch Marked
  | 0 => []
  | n+1 => weigh (w n) (f n) ++ branch w f n

def deposit (x : Marked) (w : ℕ) : Batch Marked :=
  if w = 0 then [] else [(x,w)]

theorem weigh_eq (F : Marked → ℕ) (w : ℕ) (xs : Batch Marked) :
    value F (weigh w xs) = w * value F xs := by
  by_cases h : w = 0
  · simp [weigh,h,value]
  · rw [weigh,if_neg h,scale_eq]

theorem branch_eq (F : Marked → ℕ) (w : ℕ → ℕ) (f : ℕ → Batch Marked) (n : ℕ) :
    value F (branch w f n) = ∑ i ∈ range n, w i * value F (f i) := by
  induction n with
  | zero => simp [branch,value]
  | succ n ih => rw [branch,append_eq,weigh_eq,ih,sum_range_succ,add_comm]

theorem deposit_eq (F : Marked → ℕ) (x : Marked) (w : ℕ) :
    value F (deposit x w) = w * F x := by
  by_cases h : w = 0 <;> simp [deposit,h,value]

def dualBatch (n p : ℕ) (f : ℕ → ℕ → Batch Marked) :=
  branch (fun t => p.choose t * 4^t) (fun t =>
    branch (fun e => (n-p).choose e * 2^e) (fun e => f (t+e) t) (n-p+1)) (p+1)

theorem dualBatch_eq (F : Marked → ℕ) (n p : ℕ) (f : ℕ → ℕ → Batch Marked) :
    value F (dualBatch n p f) = dualNat n p (fun a t => value F (f a t)) := by
  simp only [dualBatch,dualNat,scanNat,branch_eq]

def scatterPair (P : Shelf) (k : Fin 3) (b : Fin 11) (s : Marked) (n t c : ℕ) :=
  if n < 26 then
    branch (fun _ => 1) (fun j =>
      deposit (s.step j n t c 0) (aTick P (Event.width k) b ∅ s.base.lit n t j false) ++
      deposit (s.step j n t c 1) (aTick P (Event.width k) b ∅ s.base.lit n t j true))
      (s.base.lit+n+1)
  else []

theorem scatterPair_eq (F : Marked → ℕ) (P : Shelf) (k : Fin 3) (b : Fin 11)
    (s : Marked) (n t c : ℕ) :
    value F (scatterPair P k b s n t c) = pairNat P k b s F n t c := by
  unfold scatterPair pairNat
  split_ifs
  · simp only [branch_eq,one_mul,append_eq,deposit_eq]
  · rfl

def scatter (P : Shelf) (k : Fin 3) (q : ℕ) (b : Fin 11) (s : Marked) :=
  let n := q-s.base.size
  let r := ratio k b
  dualBatch s.base.two s.two fun i p =>
    dualBatch s.base.three s.three fun j w =>
      branch (fun l => n.choose l * r.1^l * r.2^(q-l))
        (fun l => scatterPair P k b s (i+j+l) i p j w) (n+1)

theorem scatter_eq (F : Marked → ℕ) (P : Shelf) (k : Fin 3) (q : ℕ) (b : Fin 11)
    (s : Marked) :
    value F (scatter P k q b s) =
      planNat s (q-s.base.size) q (ratio k b).1 (ratio k b).2 (pairNat P k b s F) := by
  simp only [scatter,dualBatch_eq,planNat,freeNat,branch_eq,scatterPair_eq]

#print axioms weigh_eq
#print axioms branch_eq
#print axioms deposit_eq
#print axioms dualBatch_eq
#print axioms scatterPair_eq
#print axioms scatter_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
