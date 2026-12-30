import SignLogHeapMeasure2752
import SignLogHeapRootAllowance2752

/-!
The first component of the traversal rank (cost plan H8, see `SignLogHeapMeasure2752`), and its
behaviour under the logical rules already in Lean.

* `freeSlots l H`: the free slots of the nonroot frames, `Σ_{2 ≤ j < count} (c_j − n_j)`.
* `halfSteps l H`: the remaining half-steps of the internal frames,
  `Σ_{1 ≤ j < count/2} (2 c_{2j} + 1 − STEP_j)`.
* `remaining l H = halfSteps l H + freeSlots l H`.
* `remaining_insert`: a heap that differs from `H` only at the active frame, by one more record
  and the same STEP, has `remaining` one lower, if the active frame is nonroot with a free slot.
* `remaining_matched`, `remaining_appended`: the nonroot match (`Heap.matched`) and the root-child
  append (`Heap.appended`) are such inserts.
* `remaining_advance`: an advance (STEP + 1 at an internal frame below its bound `2 c_{2a} + 1`,
  record lists kept) lowers `remaining` by one.
* `remaining_descend`, `descend_active`: a descent keeps `remaining` and raises the active index.

Hypotheses: `2 ≤ H.active < count l` and a free slot at the active frame, which hold at every match
(`MatchAt`). No other assumptions.
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false

variable {l : Layer} {H : Heap} {li ri : ℕ} {v : BitVec 256} {tw : Option ℕ}

def freeSlots (l : Layer) (H : Heap) : ℕ :=
  ∑ j ∈ Finset.Ico 2 (count l), (capacity l j - (H.frame j).recs.length)

def halfSteps (l : Layer) (H : Heap) : ℕ :=
  ∑ j ∈ Finset.Ico 1 (count l / 2), (2 * capacity l (2 * j) + 1 - (H.frame j).step)

def remaining (l : Layer) (H : Heap) : ℕ := halfSteps l H + freeSlots l H

theorem remaining_insert {H' : Heap} (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : (H.frame H.active).recs.length < capacity l H.active)
    (same : ∀ j, j ≠ H.active → H'.frame j = H.frame j)
    (len : (H'.frame H.active).recs.length = (H.frame H.active).recs.length + 1)
    (step : (H'.frame H.active).step = (H.frame H.active).step) :
    remaining l H' + 1 = remaining l H := by
  have hs : halfSteps l H' = halfSteps l H := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases e : j = H.active
    · rw [e,step]
    · rw [same j e]
  have mem : H.active ∈ Finset.Ico 2 (count l) := Finset.mem_Ico.2 ⟨ha,hc⟩
  have hf : freeSlots l H' + 1 = freeSlots l H := by
    unfold freeSlots
    rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
    have rest : ∑ j ∈ (Finset.Ico 2 (count l)).erase H.active,
        (capacity l j - (H'.frame j).recs.length) =
        ∑ j ∈ (Finset.Ico 2 (count l)).erase H.active,
        (capacity l j - (H.frame j).recs.length) :=
      Finset.sum_congr rfl (fun j m => by rw [same j (Finset.ne_of_mem_erase m)])
    rw [rest,len]
    omega
  unfold remaining
  omega

theorem remaining_matched (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : H.top.recs.length < capacity l H.active) :
    remaining l (H.matched l li ri v tw) + 1 = remaining l H := by
  have self : (H.matched l li ri v tw).frame H.active = matchedFrame l H li ri v tw := by
    simp [Heap.matched]
  refine remaining_insert ha hc room (fun j e => ?_) ?_ ?_
  · simp only [Heap.matched,Function.update_apply,if_neg e]
  · rw [self,matchedFrame_length]; rfl
  · rw [self]; rfl

theorem remaining_appended (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : H.top.recs.length < capacity l H.active) :
    remaining l (H.appended l li ri v) + 1 = remaining l H := by
  refine remaining_insert ha hc room (fun j e => appended_frame_other H e) ?_ ?_
  · rw [appended_frame_self,appended_len]; rfl
  · rw [appended_frame_self]; rfl

/-- An advance: STEP of an internal frame grows by one, every record list is kept. -/
theorem remaining_advance {H' : Heap} {a : ℕ} (ha : 1 ≤ a) (hc : a < count l / 2)
    (bound : (H.frame a).step < 2 * capacity l (2 * a) + 1)
    (same : ∀ j, j ≠ a → H'.frame j = H.frame j)
    (recs : (H'.frame a).recs = (H.frame a).recs)
    (step : (H'.frame a).step = (H.frame a).step + 1) :
    remaining l H' + 1 = remaining l H := by
  have mem : a ∈ Finset.Ico 1 (count l / 2) := Finset.mem_Ico.2 ⟨ha,hc⟩
  have hh : halfSteps l H' + 1 = halfSteps l H := by
    unfold halfSteps
    rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
    have rest : ∑ j ∈ (Finset.Ico 1 (count l / 2)).erase a,
        (2 * capacity l (2 * j) + 1 - (H'.frame j).step) =
        ∑ j ∈ (Finset.Ico 1 (count l / 2)).erase a,
        (2 * capacity l (2 * j) + 1 - (H.frame j).step) :=
      Finset.sum_congr rfl (fun j m => by rw [same j (Finset.ne_of_mem_erase m)])
    rw [rest,step]
    omega
  have hf : freeSlots l H' = freeSlots l H := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases e : j = a
    · rw [e,recs]
    · rw [same j e]
  unfold remaining
  omega

theorem remaining_descend : remaining l H.descend = remaining l H := rfl

theorem descend_active (ha : 1 ≤ H.active) (hc : H.active < count l) :
    count l - H.descend.active < count l - H.active := by
  change count l - (2 * H.active + H.top.step % 2) < _
  omega

end Alias29.U2752.LogHeap.Logical
