import Uniform2752InteriorParamCheck

/-! Require no physical source outside the 75 priced pairs. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
variable {f : Kernel} {cs : Fin 3 → ℕ → ℕ}

theorem physicalPair (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (S : Source k (i.val+1))
    (cert : ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * cs k (i.val+1) := by
  let q := i.val+1
  have hi : q ≤ 28 := i.isLt
  let s := S.family.toPaths.sched selected
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact S.family.toPaths.dom selected (Nat.succ_pos _) a r
        (S.covers hE.1 hE.2)
    · exact sum_nonneg fun c _ => S.family.toPaths.nonneg selected c a r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt k q lo hi)
    (show 0 ≤ handoff by norm_num [handoff]))
  rw [mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨d⟩ := cert c hc
  exact d.bound

theorem physicalJoint (data : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
    ∃ S : Source k (i.val+1), ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f))
    (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs k q)
    spill_ceil (fun k i lo => by
      obtain ⟨S,cert⟩ := data k i lo
      exact physicalPair wt k i lo S cert) (tick_total total)
  linarith only [bound]

#print axioms physicalPair
#print axioms physicalJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
