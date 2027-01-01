import HeavyColumnEmpty2752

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

def priced (n : Fin 5) (d : Fin n.val → ↥shifts) :=
  ∑ e ∈ canonical (L:=L) c n.val, tapeAvg k (envelope k w d e)

def Budget := ∀ (n : Fin 5) (d : Fin n.val → ↥shifts),
  priced k w c n d ≤ K * ((r:ℚ)/2048)^n.val

theorem unguarded (size : ∀ v, 0 < w v → (centers k v).card = c)
    (h : Budget k w K c r) : avg w ≤ K := by
  have upper : priced k w c 0 emptyOffset ≤ K := by
    simpa only [Fin.val_zero,pow_zero,mul_one] using h 0 emptyOffset
  refine (avgMono (fun v => empty_pay (c:=c) k w v (size v))).trans ?_
  rw [avg_fsum]
  refine le_trans (le_of_eq ?_) upper
  exact sum_congr rfl fun e _ => mean_observed k e (envelope k w emptyOffset e)
    (envelope_blind k w emptyOffset e)

def positions : Costs k L c := fun _ d e => envelope k w d e

theorem paid (size : ∀ v, 0 < w v → (centers k v).card = c)
    (n : Fin 5) (d : Fin n.val → ↥shifts) : Covers k w d (positions k w c n d) := by
  refine ⟨fun e _ => envelope_blind k w d e,?_,fun v hv _ => size v hv,?_⟩
  · intro e _ v
    exact envelope_nn k w d e _ _ _ _
  intro e _ v _ home use
  exact maximum k w d e v home (positioned k v e d home use)

#print axioms unguarded
#print axioms paid
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
