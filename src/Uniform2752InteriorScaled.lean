import Uniform2752InteriorParamMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem grouped_pair {ι : Type} [DecidableEq ι]
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1)
    (S : Source k (i.val+1))
    (key : Bool × ℕ × ℕ → ι) (cost : ι → ℕ)
    (paid : ∀ g ∈ (cases selected k (i.val+1)).image key,
      (∑ c ∈ (cases selected k (i.val+1)).filter (fun c => key c = g),
        avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
        handoff * ((cost g : ℚ) / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤
      handoff * (W k (i.val+1) *
        ((∑ g ∈ (cases selected k (i.val+1)).image key, (cost g : ℚ)) /
          ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))) := by
  let q := i.val+1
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

  rw [mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [← sum_fiberwise_of_maps_to
    (fun c => mem_image_of_mem key (s := cases selected k q) (a := c))]
  rw [Finset.sum_div, Finset.mul_sum]
  exact sum_le_sum paid

def bandKey (k : Fin 3) (q : ℕ) (c : Case) := (c.2.1, previous k q c)

theorem grouped_tickets {cs : Fin 3 → ℕ → ℕ}
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (cost : ℕ × ℕ → ℕ),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        let C := cases selected k q
        let key := bandKey k q
        (∀ g ∈ C.image key,
          (∑ c ∈ C.filter (fun c => key c = g),
            avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
            handoff * ((cost g : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))) ∧
        W k q * ((∑ g ∈ C.image key, (cost g : ℚ)) /
          ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs k q)
    (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs k q)
    spill_ceil (fun k i lo => by
      obtain ⟨rate,cost,paid,cap⟩ := data k i lo
      let S := fromTickets k (i.val+1) lo i.isLt (menuAt (i.val+1) rate)
      exact (grouped_pair k i lo S (bandKey k (i.val+1)) cost paid).trans
        (mul_le_mul_of_nonneg_left cap (by norm_num [handoff]))) (tick_total total)
  linarith only [bound]

#print axioms grouped_pair
#print axioms grouped_tickets
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
