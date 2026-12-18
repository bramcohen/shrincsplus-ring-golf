import Uniform2754ChainRimWild
import Uniform2754ChainRimCross
import Uniform2754ChainRimLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {U : Type} [DecidableEq U]

theorem sleepyAvailable (X S : Finset U) (z : U → ℕ) (n H s : ℕ)
    (sub : X ⊆ S) (hz : ∀ i ∈ S, z i ≤ 1)
    (hH : H + S.card ≤ n + ∑ i ∈ S,z i) :
    H - (∑ i ∈ X,z i) - s ≤ n-(X.card+s) := by
  have le : (∑ i ∈ S \ X,z i) ≤ (S \ X).card := by
    simpa using sum_le_sum (s := S \ X) (g := fun _ => 1)
      (fun i hi => hz i (mem_sdiff.mp hi).1)
  have add := sum_sdiff sub (f := z)
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

open _root_.Uniform2754.ChainRimWild (charge major)

def broadCost (s R n c N D j : ℕ) :=
  ((D.factorial * R.descFactorial s : ℕ):ℚ) *
    ((_root_.Uniform2754.ChainRimWild.charge N D:ℚ) / 2048^D *
      Signed.mix (sleepers (n-(D+s)) (n-(D+s))) (ChainRim.price c) j)

theorem broad (s R n H c D j N : ℕ) (cs : List Assignment.Block)
    (S B : Finset U) (w : U → ℚ) (z : U → ℕ)
    (hcs : Assignment.Partition w z S cs) (hb : B ⊆ S) (hB : B.card ≤ 3)
    (hn : S.card ≤ N) (hz : ∀ i ∈ S, z i ≤ 1)
    (hH : H + S.card ≤ n + ∑ i ∈ S,z i)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr : ∀ i ∈ S, 2048*w i ≤ if i ∈ B then 4 else 2) :
    kernelCost s R n H c cs D j ≤ broadCost s R n c N D j := by
  unfold kernelCost broadCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let T := Signed.mix (sleepers (n-(D+s)) (n-(D+s))) (ChainRim.price c) j
  rw [←tally hcs,payout,sum_powerset]
  have eq (a : ℕ) (h : a ≠ D) :
      (∑ x ∈ S.powersetCard a, (∏ i ∈ x,w i) *
        (if x.card=D then Signed.mix (sleepers (n-(D+s)) (H-(∑ i ∈ x,z i)-s))
          (ChainRim.price c) j else 0)) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [(mem_powersetCard.mp hx).2,h]
  rw [sum_eq_single D (fun b _ h => eq b h)]
  · refine le_trans (b := (∑ x ∈ S.powersetCard D,∏ i ∈ x,w i)*T) ?_ ?_
    · rw [sum_mul]
      apply sum_le_sum
      intro x hx
      obtain ⟨sub,e⟩ := mem_powersetCard.mp hx
      rw [if_pos e]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i hi => hw i (sub hi)))
      apply sleepLe
      rw [←e]
      exact sleepyAvailable x S z n H s sub hz hH
    apply mul_le_mul_of_nonneg_right _ (sleepingNN ..)
    apply (le_div_iff₀' (by positivity)).mpr
    rw [mul_sum]
    refine le_trans (b := ∑ x ∈ S.powersetCard D, ∏ i ∈ x,(2048*w i)) ?_ ?_
    · apply le_of_eq
      apply sum_congr rfl
      intro x hx
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hx).2]
    exact major S B hb hB N D hn _ (fun i hi => mul_nonneg (by norm_num) (hw i hi)) hr
  intro h
  have : S.powersetCard D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X m
    have := card_le_card (mem_powersetCard.mp m).1
    rw [(mem_powersetCard.mp m).2] at this
    exact h (mem_range.mpr (Nat.lt_succ_of_le this))
  rw [this,sum_empty]

