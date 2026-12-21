import Uniform2754ChainLateProofDpAll
import Uniform2754ChainLateProofEmitThin

/-! Express the fold over subsets of actual lane identities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
noncomputable section
variable {n : ℕ} (A : ℕ → Finset (Fin n)) (t j : ℕ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ)
    (live : ℕ → ℕ) (pending : Bool) (count flags bucket : ℕ)
    (test pad : ℕ → ℕ) (C : Finset (Fin n))

def branch (S : Finset (Fin n)) :=
  let p := resultMasks A (t/4) t C S (test S.card) (pad S.card)
  if t%4 = 3 ∨ t = j then
    price p.1 p.2 t (decide (t = j)) * cont ⟨live S.card,pending,count,flags,[],[],bucket⟩
  else cont (CensusDp.normalize ⟨live S.card,pending,count,flags,p.1,p.2,bucket⟩)

theorem emit_labeled (b : ℕ) :
    let L := liveList A (t/4) t C
    let D := deadList A (t/4) t C
    (∑ S ∈ C.powerset, branch A t j price cont live pending count flags bucket test pad C S) /
      (2:ℚ)^C.card =
    ∑ i ∈ range (C.card+1), emitTo price cont t j b C.card L.length L D
      (live i) pending count flags bucket (test i) (pad i) ((C.card.choose i:ℚ)/2^C.card) i := by
  let m := wordAt A (t/4) t
  let U := tracked A (t/4) t ∩ C
  have sub : (lanes m U).toFinset ⊆ C := by rw [lanes_set]; exact inter_subset_right
  have e := emit_average price cont t j b (deadList A (t/4) t C) live pending count flags bucket
    test pad C (lanes m U) m (lanes_distinct _ _) sub
  have len : (lanes m U).length = (maskList m U).length := by rw [←lanes_map,List.length_map]
  rw [lanes_map,len] at e
  exact e

theorem branch_inside {S V : Finset (Fin n)} (mid : t%4 ≠ 3) (early : t ≠ j)
    (sub : S ⊆ C) (agree : tracked A (t/4) t ∩ S = tracked A (t/4) t ∩ V)
    (up : Update (tracked A (t/4) t) (A t) V (test S.card) (pad S.card))
    (size : live S.card = V.card) :
    branch A t j price cont live pending count flags bucket test pad C S =
      cont ⟨V.card,pending,count,flags,liveList A (t/4) (t+1) V,
        deadList A (t/4) (t+1) V,bucket⟩ := by
  unfold branch
  dsimp only
  rw [if_neg (not_or.mpr ⟨mid,early⟩),size]
  exact congrArg cont (next_history rfl sub agree up pending count flags bucket)

theorem branch_close {S V : Finset (Fin n)} (close : t%4 = 3 ∨ t = j)
    (sub : S ⊆ C) (agree : tracked A (t/4) t ∩ S = tracked A (t/4) t ∩ V)
    (up : Update (tracked A (t/4) t) (A t) V (test S.card) (pad S.card))
    (size : live S.card = V.card) (fee : ℚ)
    (pays : ∀ l r, (l ++ r).Perm (allMasks A (t/4) (t+1)) →
      price l r t (decide (t=j)) = fee) :
    branch A t j price cont live pending count flags bucket test pad C S =
      fee * cont ⟨V.card,pending,count,flags,[],[],bucket⟩ := by
  unfold branch
  dsimp only
  rw [if_pos close,size,pays _ _ (result_all rfl sub agree up)]

#print axioms emit_labeled
#print axioms branch_inside
#print axioms branch_close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
