import Uniform2754ChainLateProofDpFold
import Uniform2754ChainLateProofDpEmit

/-! The complete step is a uniform average over subsets of actual live lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
noncomputable section
variable {n : ℕ} (j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ) (h : Hist)

theorem subset_step (C : Finset (Fin n)) (L : List (Fin n)) (m : Fin n → ℕ)
    (distinct : L.Nodup) (sub : L.toFinset ⊆ C) (live : h.live = C.card)
    (masks : h.liveMasks = L.map m) :
    stepOp n j t coarse rate price cont h =
      (∑ S ∈ C.powerset, actions n j t coarse rate h S.card 1
        (evaluate j t coarse price cont h (partitionMasks m L (S ∩ L.toFinset)))) /
      (2:ℚ)^C.card := by
  rw [step_fold,live,masks,List.length_map]
  exact (thinSplits C L m distinct sub
    (fun i q => actions n j t coarse rate h i 1 (evaluate j t coarse price cont h q))).symm

def evaluateSet (A : ℕ → Finset (Fin n)) (C S : Finset (Fin n)) (o : Output) :=
  let m := resultMasks A (t/4) t C S o.test C.card
  let bucket := resetBucket j t coarse h
  if t%4 = 3 ∨ t = j then
    price m.1 m.2 t (decide (t=j)) * cont ⟨o.live,o.pending,o.count,o.flags,[],[],bucket⟩
  else cont (CensusDp.normalize ⟨o.live,o.pending,o.count,o.flags,m.1,m.2,bucket⟩)

theorem labeled_stepOp (A : ℕ → Finset (Fin n)) (C : Finset (Fin n))
    (live : h.live = C.card) (l : h.liveMasks = liveList A (t/4) t C)
    (d : h.deadMasks = deadList A (t/4) t C) :
    stepOp n j t coarse rate price cont h =
      (∑ S ∈ C.powerset, actions n j t coarse rate h S.card 1
        (evaluateSet j t coarse price cont h A C S)) / (2:ℚ)^C.card := by
  let m := wordAt A (t/4) t
  let U := tracked A (t/4) t ∩ C
  have sub : (lanes m U).toFinset ⊆ C := by rw [lanes_set]; exact inter_subset_right
  rw [subset_step j t coarse rate price cont h C _ m (lanes_distinct _ _) sub live
    (l.trans (lanes_map m U).symm)]
  congr 1
  apply sum_congr rfl
  intro S _
  apply congrArg (actions n j t coarse rate h S.card 1)
  funext o
  unfold evaluate evaluateSet resultMasks
  rw [live,d]

#print axioms labeled_stepOp
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
