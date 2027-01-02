import SourceWideSplit2752
import SourceShiftBlock2752
import SourceContentProof2752

/-! SourceLean2752.md, Wide Walk rows without basis emissions. -/
namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

open Content Pool
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Sweep

def jointContent (u b q : ℕ) (a : Row) (V : Vec) : Batch Output :=
  if fitsVec V (2^590) (a.n+1) then cachedVec u b q a V
  else
    let g := content V (a.n+1)
    scale g (jointVec u b q a (fun e => V e / g))

theorem jointDot (u b q : ℕ) (F : Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (a : Row) (V : Vec) :
    value (priceAt F) (jointContent u b q a V) =
      dot (vectorPrice u b q F a) V (a.n+1) := by
  rw [← FixedUnit.row_dot u b q F hb hq]
  unfold jointContent emitContent
  split
  · rfl
  · simp only [scale_eq, jointVec_eq]

def jointMerge (u b q : ℕ) (xs : Batch Output) (ys : Batch Entry) :=
  bundle rowIndex 26 (jointContent u b q)
    (expand (good u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

theorem jointMerge_eq (u b q : ℕ) (F : Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (jointMerge u b q xs ys) =
    value (priceAt F) (merged u b q xs ys) := by
  rw [jointMerge, good_eq, merged, append_eq, append_eq, render_eq u b q F hb hq]
  refine congrArg₂ Nat.add ?_ rfl
  exact bundle_eq _ _ _ _ _ _ _ (jointDot u b q F hb hq)

def jointRun (s : Config) : ℕ → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
    radix stateIndex 27 (jointMerge s.u b s.q (jointRun s b)
      (scale (Products.multiplier s.u s.q b) (youngList s.u b s.q (mass s (b-1)))))

theorem jointRun_eq (s : Config) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (b : ℕ)
    (hb : b ≤ 7) (F : Price) :
    value (priceAt F) (jointRun s b) = value (priceAt F) (runShift s b) := by
  rw [runShift_eq]
  induction b generalizing F with
  | zero => rfl
  | succ b ih =>
    by_cases z : b = 0
    · subst b
      rfl
    have h : b ≤ 7 := by omega
    rw [jointRun, runContent, if_neg z, if_neg z, radix_eq, radix_eq,
      jointMerge_eq _ _ _ _ h hq, FixedUnit.merged_value _ _ _ _ h hq,
      merged_scaled _ _ _ _ _ hu h hq, merged_scaled _ _ _ _ _ hu h hq]
    exact congrArg₂ Nat.add (ih h (fun i _ w => ordinaryPrice s.u b s.q F (i,w))) rfl

#print axioms jointDot
#print axioms jointMerge_eq
#print axioms jointRun_eq
end RetainPacked2752.WideRow
