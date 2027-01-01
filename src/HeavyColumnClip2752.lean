import HeavyColumnRate2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] (k : Fin 3) (w : Trials L → ℚ)
  (K : ℚ) (c r : ℕ)

abbrev Costs (k : Fin 3) (L : Type) (c : ℕ) :=
  (n : Fin 5) → (Fin n.val → ↥shifts) → ListKey L c n.val → ChargeAt k (Unit ⊕ L)

theorem clip_bound (G : Costs k L c)
    (h : ∀ n d, Covers k w d (G n d))
    (cap : ∀ (n : Fin 5) d, ∑ e ∈ canonical (L:=L) c n.val, tapeAvg k (G n d e) ≤
      K * ((r:ℚ)/2048)^n.val)
    (nn : 0 ≤ K) (free : guarded k w ≤ K) :
    guarded k w ≤ K * clip c r := by
  rw [guarded_eq] at free ⊢
  let p : Trials L → Charge L :=
    fun v n d g => charge k d (G n d) v g / (Fintype.card (Trials L) : ℚ)
  refine GuardPower.compare univ (helper k) (target k) _ p 0 K c r ?_ ?_ ?_ nn free
  · exact fun v _ n d g => div_nonneg (charge_nn k w d (G n d) (h n d) v g) (by positivity)
  · exact fun v _ n d g use => div_le_div_of_nonneg_right
      (charge_pay k w d (G n d) (h n d) v g use) (by positivity)
  · exact fun n d => average_bound k w d (G n d) (h n d) K r (cap n d)

#print axioms clip_bound
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
