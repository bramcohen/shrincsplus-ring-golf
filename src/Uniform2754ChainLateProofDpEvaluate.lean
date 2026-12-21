import Uniform2754ChainLateProofDpClosing
import Uniform2754ChainLateProofDpSubsets

/-! Read a labeled transition as the continuation times this day's block price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Finset CensusDp
noncomputable section
variable {n j t : ℕ} {A : ℕ → Finset (Fin n)} {C S V : Finset (Fin n)}
    {price : List ℕ → List ℕ → ℕ → Bool → ℚ}

def Prices (j : ℕ) (A : ℕ → Finset (Fin n))
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) : Prop :=
  ∀ t ≤ j, t%4 = 3 ∨ t = j → ∀ l d : List ℕ, (l ++ d).Perm (allMasks A (t/4) (t+1)) →
    price l d t (decide (t=j)) = closeCost j A t

theorem evaluate_next (ht : t < j) (hp : Prices j A price)
    (coarse : Bool) (cont : Hist → ℚ) (h : Hist) (o : Output) (sub : S ⊆ C)
    (agree : tracked A (t/4) t ∩ S = tracked A (t/4) t ∩ V)
    (up : Update (tracked A (t/4) t) (A t) V o.test C.card) (size : o.live = V.card) :
    evaluateSet j t coarse price cont h A C S o =
      closeCost j A t * cont ⟨V.card,o.pending,o.count,o.flags,
        liveList A ((t+1)/4) (t+1) V,deadList A ((t+1)/4) (t+1) V,resetBucket j t coarse h⟩ := by
  unfold evaluateSet
  dsimp only
  rw [size]
  split
  next e =>
    have eq : t+1 = 4*((t+1)/4) := by omega
    obtain ⟨l,d⟩ := begin_masks A ((t+1)/4) V
    rw [←eq] at l d
    rw [hp t ht.le e _ _ (result_all rfl sub agree up),l,d]
  next e =>
    have one : closeCost j A t = 1 := by simp [closeCost,e]
    rw [one,one_mul,show (t+1)/4 = t/4 by omega,
      next_history rfl sub agree up]

#print axioms evaluate_next
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
