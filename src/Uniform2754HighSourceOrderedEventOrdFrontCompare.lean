import Uniform2754HighSourceOrderedEventOrdFrontBlock
import Uniform2754HighSourceOrderedEventOrdFrontChecks
import Uniform2754HighSourceOrderedEventOrdFrontTerminal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (pat : Pat) (p : Fin 4) (endPay : Res → Bool → ℚ)
  (H K : Ticket → Prop)

/-- For a front in slot p only the preceding p days pay the correction.
The reference ignores off-site resolution on the forbidden day. -/
theorem compare_front (he : FrontPay p endPay)
    (hr : ranksOnly H) (hw : matchesPat x a H pat) (hk : logEvent k x H K a)
    (ht : a+4 ≤ 46) (c : Bool) (hc : ∀ y, K y → decide (onS k x y a) = c) :
    weight K (fun y => endPay (board k x a 4 y) (decide (onS k x y (a+4)))) ≤
      (2046/2045 : ℚ)^p.val *
        (probability K * frontBack k a pat p endPay 4 (fun _ => false) c) := by
  let V := frontPrices k a pat p endPay
  have h := front_block k x a pat p V H K (front_checks k a pat p endPay he) hr hw hk ht
  have hv : ∀ y, K y → score k x a V 0 y = V 0 (fun _ => false) c := by
    intro y hy
    have hm : board k x a 0 y = fun _ => false := by
      funext i
      simp [board,hist]
    rw [score,hm,Nat.add_zero,hc y hy]
  rw [fixed_value K _ _ hv] at h
  exact h

theorem compare_front_joint (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1))
    (hr : ranksOnly H) (hw : matchesPat x a H pat) (hk : logEvent k x H K a)
    (ht : a+4 ≤ 46) (c : Bool) (hc : ∀ y, K y → decide (onS k x y a) = c) :
    let F := forbid p (jointPay paid fee tail n)
    weight K (fun y => F (board k x a 4 y) (decide (onS k x y (a+4)))) ≤
      (2046/2045 : ℚ)^p.val * (probability K * frontBack k a pat p F 4 (fun _ => false) c) :=
  compare_front k x a pat p _ H K (joint_front p paid fee tail n hf hn hm) hr hw hk ht c hc

#print axioms compare_front_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
