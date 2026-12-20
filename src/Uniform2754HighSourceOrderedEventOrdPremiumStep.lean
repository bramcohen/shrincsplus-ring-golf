import Uniform2754HighSourceOrderedEventOrdPremiumTransition
import Uniform2754HighSourceOrderedEventOrdPremiumCertificate

/-! Convert an unnormalised block certificate to a conditional transition
bound. Null histories contribute zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (b : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE) (next : ℕ → X)

theorem certified_step (u j : ℕ) (p : ↥R → ℚ) (ha : 4*b+4 ≤ 46)
    (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (4*b + d.val))
    (V : X → ℚ) (w : ℚ) (hw : 0 ≤ w)
    (c : PriceCertificate k x b R H out (fun n => V (next n)) u j p)
    (href : reference R H out p (fun e => V (next (countC e))) ≤
        probability (history H) * w) :
    ∑ z, transition k x b R H out next z * V z ≤ blockScale u j b R * w := by
  rw [transition_sum]
  have hscale : 0 ≤ blockScale u j b R := zero_le_one.trans (scale_pos u j b R)
  rcases (probNN (history H)).eq_or_lt with he|hp
  · rw [← he,div_zero]
    exact mul_nonneg hscale hw
  rw [div_le_iff₀ hp]
  have hc := certified_pool k x b R H out (fun n => V (next n)) u j p ha ho c
  refine hc.trans ?_
  rw [mul_assoc, mul_comm w]
  exact mul_le_mul_of_nonneg_left href hscale

#print axioms certified_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
