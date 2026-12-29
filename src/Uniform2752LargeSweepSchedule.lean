import Uniform2752LargeSweepBudget
import Uniform2752LargeSweepWalk
import Uniform2752MarkedPartition

/-! Sweep reduction with separate ticket cover and directed evaluation obligations. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section

/-- Initial binomial mass on the retained support. -/
def startMass (k : Fin 3) (q : ℕ) (i : Fin 30) : ℚ :=
  let u := 16 * 2^k.val
  ((q.choose i.val * (u-1)^(q-i.val) : ℕ) : ℚ) / ((u^q : ℕ) : ℚ)

theorem startMass_nonneg (k : Fin 3) (q : ℕ) (i : Fin 30) : 0 ≤ startMass k q i := by
  unfold startMass
  dsimp
  positivity

def preceding (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints true false).filter (· < e)).sup id

structure Schedule where
  terminal : ℕ → Fin 30 → ℚ
  block : ℕ → Fin 11 → Block (Fin 30)

def Schedule.blocks (s : Schedule) (e : ℕ) := List.ofFn (s.block e)

def Schedule.cost (s : Schedule) (k : Fin 3) (q e : ℕ) : ℚ :=
  ∑ i, startMass k q i * walk (preceding e) e (s.terminal e) (s.blocks e) (decide (e = 1)) i

def Schedule.directedCost (s : Schedule) (k : Fin 3) (q e : ℕ) : ℚ :=
  quote (startMass k q) (s.terminal e)
    ((s.blocks e).map (splitBlock (preceding e) e)) (decide (e = 1))

theorem sweep_of_schedule (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k)
    (s : Schedule)
    (cover : ∀ e ∈ MiddleBand.endpoints true false,
      prob q (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true false e a r)
        ≤ s.cost k q e)
    (evalBound : (∑ e ∈ MiddleBand.endpoints true false, s.directedCost k q e) ≤ sweepBound k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
        ≤ sweepTicks k q := by
  apply le_trans _ (sweep_budget k q lo hi)
  apply mul_le_mul_of_nonneg_left _ (W_nonneg k q)
  apply add_le_add le_rfl
  refine (MiddleBand.partition k true false (fun a r => Event.regular k a r) (q := q)).le.trans ?_
  refine le_trans (sum_le_sum fun e he => (cover e he).trans ?_) evalBound
  exact walk_le _ _ _ _ _ _ (startMass_nonneg k q)

#print axioms sweep_of_schedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
