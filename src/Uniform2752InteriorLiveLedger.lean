import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorJointLedger

/-! LiveLedgerTotal2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem liveExactPair {f : Kernel} (checks : LiveChecks f)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * exactPair f k (i.val+1) := by
  let q := i.val+1
  let s := caseMass k q lo i.isLt
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact caseCover lo i.isLt a r hE.1 hE.2
    · exact sum_nonneg fun c _ => casePositive lo i.isLt c a r
  rw [exactPair,mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [← pairCost, Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  let hi : q ≤ 28 := i.isLt
  by_cases live : ∃ a r, s c a r ≠ 0
  · obtain ⟨v,⟨cert⟩⟩ := checks k q lo hi c hc live
    refine le_trans ?_ cert.bound
    exact avgMono fun a => avgMono fun r => caseBound lo hi v c a r
  · have hz : ∀ a r, s c a r = 0 := fun a r => by
      by_contra hne
      exact live ⟨a,r,hne⟩
    simp only [avg, hz, sum_const_zero, zero_div]
    unfold handoff kernelCost
    positivity

theorem liveExactTotal {f : Kernel} (checks : LiveChecks f)
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => by
      exact liveExactPair checks k i lo) (exactTotal price)
  linarith only [bound]

theorem certificate_joint_of_ledger (tests : LedgerTests jointLedgers)
    (pairs : PairBound fastJointKernel cs75) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 := by
  refine liveExactTotal (f := fastJointKernel) ?_ (exactSum_le_of_pairBound pairs)
  rw [fastJointKernel_eq]
  exact liveOfFixed (fixedOfLedgers tests)

#print axioms liveExactPair
#print axioms liveExactTotal
#print axioms certificate_joint_of_ledger
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
