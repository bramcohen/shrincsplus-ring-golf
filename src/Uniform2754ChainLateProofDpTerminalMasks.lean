import Uniform2754ChainLateProofDpFull
import Uniform2754ChainLateProofDpAll

/-! The final thinning keeps every live label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] {A : ℕ → Finset I} {j : ℕ}

theorem live_length (A : ℕ → Finset I) (b t : ℕ) (C : Finset I) :
    (liveList A b t C).length ≤ C.card := by
  rw [liveList,mask_length]
  exact card_le_card inter_subset_right

theorem terminal_masks (h : Hist) (C : Finset I) (live : h.live = C.card)
    (l : h.liveMasks = liveList A (j/4) j C) (d : h.deadMasks = deadList A (j/4) j C)
    (group : A j = if C.card ≤ 3 then C else ∅) :
    ((finalMasks j h).1 ++ (finalMasks j h).2).Perm (allMasks A (j/4) (j+1)) := by
  have up : Update (tracked A (j/4) j) (A j) C
      (if 0 < C.card && C.card ≤ 3 then 2 else 3) C.card := by
    rw [group]
    by_cases small : C.card ≤ 3
    · by_cases pos : 0 < C.card
      · right; right
        simp only [small,pos,decide_true,Bool.and_self,if_true]
        exact ⟨trivial,trivial,Subset.rfl,inter_subset_right⟩
      · left
        have empty : C = ∅ := card_eq_zero.mp (by omega)
        simp [empty]
    · left
      simp [small]
  obtain ⟨a,b⟩ := update_masks rfl up
  unfold finalMasks
  rw [live,l,d]
  exact (a.append b).trans (all_perm A (j/4) (j+1) C)

#print axioms terminal_masks
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
