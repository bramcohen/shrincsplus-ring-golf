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

def exactPair (f : Kernel) (k : Fin 3) (q : ℕ) :=
  W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))

def exactSum (f : Kernel) :=
  ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then exactPair f k (i.val+1) else 0

theorem unroundedPair
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (S : Source k (i.val+1))
    (cert : ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * exactPair f k (i.val+1) := by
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
  rw [exactPair,mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨d⟩ := cert c hc
  exact d.bound

theorem physicalPair (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (S : Source k (i.val+1))
    (cert : ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * cs k (i.val+1) := by
  exact (unroundedPair k i lo S cert).trans
    (mul_le_mul_of_nonneg_left (wt k _ lo i.isLt) (by norm_num [handoff]))

theorem headroom (n : ℕ) :
    (3752528 : ℚ) + handoff * n ≤ 4271 * 2^19 ↔ n ≤ 2226783148 := by
  unfold handoff
  constructor
  · intro h
    by_contra bad
    have big : (2226783149 : ℚ) ≤ n := by exact_mod_cast (show 2226783149 ≤ n by omega)
    linarith only [big,h]
  · intro h
    have small : (n : ℚ) ≤ 2226783148 := by exact_mod_cast h
    linarith only [small]

theorem exactTotal (price : 257 * exactSum f ≤ 572283269120) :
    (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * exactPair f k (i.val+1) else 0) ≤
      4271 * 2^19 := by
  have eq : (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * exactPair f k (i.val+1) else 0) =
      (tickSum spillTicks : ℚ) + handoff * exactSum f := by
    simp only [tickSum,exactSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> simp
  have sp : tickSum spillTicks = 3752528 := spill_ceil_sum
  rw [eq,sp,handoff]
  linarith only [price]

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

theorem unroundedJoint (data : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
    ∃ S : Source k (i.val+1), ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => by
      obtain ⟨S,cert⟩ := data k i lo
      exact unroundedPair k i lo S cert) (exactTotal price)
  linarith only [bound]

#print axioms unroundedPair
#print axioms headroom
#print axioms exactTotal
#print axioms unroundedJoint
#print axioms physicalPair
#print axioms physicalJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
