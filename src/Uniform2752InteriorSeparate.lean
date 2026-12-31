import Uniform2752InteriorQuotas

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem separate_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (f : Kernel),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        (∀ c ∈ cases selected k q, Nonempty (SourceCheck S c f)) ∧
        pairY f k q ≤ quota k q) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs75 k q)
    spill_ceil (fun k i lo => by
      obtain ⟨rate,f,cert,cap⟩ := data k i lo
      let q := i.val+1
      let S := fromTickets k q lo i.isLt (menuAt q rate)
      have h : exactPair f k q ≤ cs75 k q :=
        (quota_iff k q (pairY f k q)).mpr (.inr cap)
      exact (unroundedPair k i lo S cert).trans
        (mul_le_mul_of_nonneg_left h (by norm_num [handoff]))) (tick_total total75.le)
  linarith only [bound]

theorem separate_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (s : Finset (Bool × ℕ × ℕ)) (f : Kernel) (n : ℕ)
    (cert : ∀ c ∈ s, Nonempty (SourceCheck S c f))
    (cap : (∑ c ∈ s, f k q c (previous k q c)) ≤ n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q) := by
  have upper : ((∑ c ∈ s, f k q c (previous k q c) : ℕ) : ℚ) ≤ (n : ℚ) :=
    Nat.cast_le.mpr cap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right upper (show 0 ≤ denom k q by unfold denom; positivity))
    (show 0 ≤ handoff by norm_num [handoff]))
  rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [← S.family.toPaths.average selected c]
  obtain ⟨check⟩ := cert c hc
  exact check.bound

#print axioms separate_tickets
#print axioms separate_members
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
