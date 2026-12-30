import SourceFreshWord2752
import SourceWideRun2752
import SourceAdaptiveBundle2752

/-! SourceLean2752.md, Adaptive grouping for state and row batches. -/
namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

open Content Pool
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Sweep

def fastMerge (u b q : ℕ) (xs : Batch Output) (ys : Batch Entry) :=
  adaptiveBundle rowIndex 26 (jointContent u b q)
    (expand (good u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

theorem fastMerge_eq (u b q : ℕ) (F : Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (fastMerge u b q xs ys) =
    value (priceAt F) (merged u b q xs ys) := by
  rw [fastMerge, good_eq, merged, append_eq, append_eq, render_eq u b q F hb hq]
  refine congrArg₂ Nat.add ?_ rfl
  exact adaptiveBundle_eq _ _ _ _ _ _ _ (jointDot u b q F hb hq)

-- SourceUniformStart2752.md
def freshList (s : Config) (b : Nat) : Batch Entry :=
  let q := s.q
  concat (fun k => concat (fun x => concat (fun y => concat (fun a => concat (fun t =>
    let w : State := ⟨k,x,y,0,a,t,0⟩
    keep q w (Fresh.startWord s b w))
    (min y 1+1)) (min x 1+1)) (q-k-x+1)) (q-k+1)) (q+1)

theorem freshList_eq (s : Config) (b : Nat) :
    freshList s b = youngList s.u b s.q (mass s (b-1)) := by
  have h : Fresh.startWord s b = youngWord s.u b s.q (mass s (b-1)) :=
    funext (Fresh.startWord_eq s b)
  rw [freshList, h] <;> rfl

def fastRun (s : Config) : ℕ → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
    adaptive stateIndex 27 (fastMerge s.u b s.q (fastRun s b)
      (scale (Products.multiplier s.u s.q b) (freshList s b)))

theorem fastRun_eq (s : Config) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (b : ℕ)
    (hb : b ≤ 7) (F : Price) :
    value (priceAt F) (fastRun s b) = value (priceAt F) (runShift s b) := by
  rw [runShift_eq]
  induction b generalizing F with
  | zero => rfl
  | succ b ih =>
    by_cases z : b = 0
    · subst b
      rfl
    have h : b ≤ 7 := by omega
    rw [fastRun, runContent, freshList_eq, if_neg z, if_neg z, adaptive_eq, radix_eq,
      fastMerge_eq _ _ _ _ h hq, FixedUnit.merged_value _ _ _ _ h hq,
      merged_scaled _ _ _ _ _ hu h hq, merged_scaled _ _ _ _ _ hu h hq]
    exact congrArg₂ Nat.add (ih h (fun i _ w => ordinaryPrice s.u b s.q F (i,w))) rfl

#print axioms freshList
#print axioms freshList_eq
#print axioms fastMerge_eq
#print axioms fastRun_eq
end RetainPacked2752.WideRow
