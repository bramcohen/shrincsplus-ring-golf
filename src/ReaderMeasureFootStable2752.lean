import ReaderMeasureFoot2752

/-! The protected set is constant under arbitrary changes off it.
ReaderMeasureSpace2752, Computing the common retained record. -/
namespace Uniform2752.Reader.Prep.Measure.Policy
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Uniform2752.Reuse.Mask Uniform2752.Reuse.Mask.LogRows
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
attribute [local irreducible] layoutDeep
variable {D : Finset Query} (a : Policy D) (x y : D → Ans)
    (same : ∀ d, a.foot x d → x d = y d)
include same

theorem first_eq : a.firstLayer x = a.firstLayer y := by
  have r := a.replace x y same
  have t : (a.calls.ht3 (tau a.hb 3 0 x)).need (fun j => x j.val) =
      (a.calls.ht3 (tau a.hb 3 0 y)).need (fun j => y j.val) := by
    rw [← r.endpoints 3 0 (by decide)]
    exact (a.calls.ht3 _).need_same _ r.ht3
  funext d
  unfold firstLayer
  rw [t]

theorem last_eq : a.lastLayer x = a.lastLayer y := by
  have r := a.replace x y same
  funext d
  apply propext
  refine exists_congr fun p => ?_
  have clear : clearAt a.hb a.calls p x ↔ clearAt a.hb a.calls p y := r.cleared p
  have carry : ownerCarry a.hb a.calls p x = ownerCarry a.hb a.calls p y := r.carry p
  rw [← clear,← carry]
  refine and_congr_right fun on => ?_
  have e := Owner.need_same a.retry p (a.entry p (ownerCarry a.hb a.calls p x)) x y
    (fun q h => same q (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,on,h⟩)))))))
  rw [e]

theorem stable : a.foot x = a.foot y := by
  have r := a.replace x y same
  have two := (top a.hb a.calls).need_same a.hb a.calls.ht2 x y
    (fun b => by
      have h : (top a.hb a.calls).prev b x = (top a.hb a.calls).prev b y := r.three
      rw [Step.tag,Step.tag,h,r.endpoints 2 _ (by decide)]) r.ht2
  have one := (suffix a.hb a.calls).need_same a.hb a.calls.ht1 x y
    (fun b => by
      have h : (suffix a.hb a.calls).prev b x = (suffix a.hb a.calls).prev b y := (r.two b.2).2
      rw [Step.tag,Step.tag,h,r.endpoints 1 _ (by decide)]) r.ht1
  have zero := (branch a.hb a.calls).need_same a.hb a.calls.ht0 x y
    (fun b => by
      have h : (branch a.hb a.calls).prev b x = (branch a.hb a.calls).prev b y := (r.one b.2).2
      rw [Step.tag,Step.tag,h,r.endpoints 0 _ (by decide)]) r.ht0
  funext d
  unfold foot
  rw [a.first_eq x y same,two,one,zero,a.last_eq x y same]

omit same in
def freeze (x : D → Ans) (d : D) : Option Ans := if a.foot x d then some (x d) else none

theorem freeze_eq : a.freeze x = a.freeze y := by
  funext d
  unfold freeze
  rw [← a.stable x y same]
  by_cases h : a.foot x d
  · rw [if_pos h,if_pos h,same d h]
  · simp [h]

#print axioms first_eq
#print axioms last_eq
#print axioms stable
#print axioms freeze_eq
end
end Uniform2752.Reader.Prep.Measure.Policy
