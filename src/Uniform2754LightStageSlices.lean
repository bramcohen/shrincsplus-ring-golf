import Uniform2754LightSourceChecks
import Uniform2754LightDotSlices

/-! UNTESTED. Three independently shardable checks per k. Profiles are
read at their representatives so no table invariance proof is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
open _root_.Uniform2754.LightSlotTail
noncomputable section
set_option maxHeartbeats 2400000

def matrixSlice (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    matrixRowCheck u b q next digit k false g d &&
    matrixRowCheck u b q next digit k true g d

theorem matrix_of_slices (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (slices : ∀ k ≤ q, matrixSlice u b q next digit k = true) :
    MatrixSource u b q next digit := by
  apply matrix_of_rows
  intro k hk h g hg d hd
  have s := slices k hk
  simp only [matrixSlice, List.all_eq_true, List.mem_range, Bool.and_eq_true] at s
  cases h
  · exact (s g hg d hd).1
  · exact (s g hg d hd).2

def stageWindowCheck (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) (w : Window) : Bool :=
  let c := min (cut w) (min 8 q)
  decide (∀ h : Bool,
    1999 * ((den u b / 4096)^q * (∑ n ∈ range (c + 1), ∑ e ∈ range (n+1),
      matrixCharge q next digit w h n e * coeff (profileRep w) n e)) ≤
        2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w) ∧
    2000 * packedSpill q c (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
      (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
        (tailPeak u b q next h w)) ≤ S^(w.x+w.y) * budget u b q p h w)

theorem stage_of_slices (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) (hd : 4096 ∣ den u b)
    (matrix : ∀ k ≤ q, matrixSlice u b q next digit k = true)
    (profiles : ∀ k ≤ q, profileBatch u b q (fun w => coeff (profileRep w)) k = true)
    (windows : ∀ k ≤ q, windowSlice q k (stageWindowCheck u b q p next digit coeff cut) = true) :
    Stage u b q p next := by
  have prof := profile_of_batches u b q (fun w => coeff (profileRep w))
    (fun _ _ => rfl) profiles
  refine stage_with_cuts u b q p next digit _ hd (matrix_of_slices u b q next digit matrix)
    prof (fun w => min (cut w) (min 8 q)) (fun _ _ => min_le_right _ _) ?_ ?_
  · intro h w hw
    have ok := windowSlice_sound windows w hw
    unfold stageWindowCheck at ok
    exact (of_decide_eq_true ok h).1
  · intro h w hw
    have ok := windowSlice_sound windows w hw
    unfold stageWindowCheck at ok
    exact (of_decide_eq_true ok h).2

#print axioms stage_of_slices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
