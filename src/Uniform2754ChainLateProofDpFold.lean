import Uniform2754ChainLateProofDpLinear

/-! Rewrite the actual step as a thinning average of the activation sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
set_option maxHeartbeats 1200000

variable (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ) (h : Hist)

def evaluate (q : List ℕ × List ℕ) (o : Output) : ℚ :=
  let m := stepMasks (dateMask t) o.test h.live q.1 (q.2 ++ h.deadMasks)
  let bucket := resetBucket j t coarse h
  if t%4 = 3 ∨ t = j then
    price m.1 m.2 t (decide (t=j)) * cont ⟨o.live,o.pending,o.count,o.flags,[],[],bucket⟩
  else cont (normalize ⟨o.live,o.pending,o.count,o.flags,m.1,m.2,bucket⟩)

theorem step_actions :
    stepOp n j t coarse rate price cont h =
      ∑ i ∈ range (h.live+1),
        actions n j t coarse rate h i ((h.live.choose i : ℚ)/2^h.live)
          (fun o => ((splits h.liveMasks).map fun q =>
            thinWeight h.live h.liveMasks.length i q.1.length *
              evaluate j t coarse price cont h q o).sum) := by
  rfl

theorem split_actions (i : ℕ) (w : ℚ) :
    actions n j t coarse rate h i w
      (fun o => ((splits h.liveMasks).map fun q =>
        thinWeight h.live h.liveMasks.length i q.1.length *
          evaluate j t coarse price cont h q o).sum) =
      w * ((splits h.liveMasks).map fun q =>
        thinWeight h.live h.liveMasks.length i q.1.length *
          actions n j t coarse rate h i 1 (evaluate j t coarse price cont h q)).sum := by
  let F := fun (q : List ℕ × List ℕ) o =>
    thinWeight h.live h.liveMasks.length i q.1.length * evaluate j t coarse price cont h q o
  rw [←mul_one w,actions_scale,actions_list _ _ _ _ _ _ _ _ _ F,mul_one]
  simp only [F,actions_mul]

theorem step_fold :
    stepOp n j t coarse rate price cont h =
      ∑ i ∈ range (h.live+1), ((h.live.choose i:ℚ)/2^h.live) *
        ((splits h.liveMasks).map fun q =>
          thinWeight h.live h.liveMasks.length i q.1.length *
            actions n j t coarse rate h i 1 (evaluate j t coarse price cont h q)).sum := by
  rw [step_actions]
  exact sum_congr rfl fun i _ => split_actions _ _ _ _ _ _ _ _ i _

#print axioms step_fold
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
