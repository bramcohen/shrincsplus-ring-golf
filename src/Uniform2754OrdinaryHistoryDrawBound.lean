import Uniform2754OrdinaryHistoryDrawTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

def charge (rules : Draws.Rules) (fuel q z : ℕ) (d : Fin 4) (m : Paired.Mask)
    (r : H → Choice) (b : H → Run) (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (W : Bids H → H → Bool → ℚ) (g : Bids H → H → Status) (T : ℕ → ℕ → ℚ) :=
  avg fun x : Row H 8 =>
    ∑ i ∈ (remaining rules fuel q z d m r b V).choices, ∑ e ∈ (Y x).choices, (i.2 * e.2) *
      amount (W (i.1,e.1)) (g (i.1,e.1)) T

theorem terminalBound (rules : Draws.Rules) (fuel : ℕ) (sub : P ⊆ Fintype.piFinset Z)
    (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (W : Bids H → H → Bool → ℚ) (g : Bids H → H → Status) (N : H → ℚ)
    (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (ok : ∀ (x : Row H 8),∀ i ∈ (remaining rules fuel q z d m r b V).choices,
      ∀ e ∈ (Y x).choices,∀ j,Input p w (pairBox p Z w (i.1,e.1) j) (g (i.1,e.1) j)
        (fun y => N j * W (i.1,e.1) j y)) :
    (∑ a ∈ P,laterMass rules fuel q z d m r b (p ∘ a) w V * nextBill (p ∘ a) w Y) ≤
      (∏ j,N j)*charge rules fuel q z d m r b V Y W g T := by
  rw [terminalEq rules fuel sub]
  unfold terminal charge
  rw [←avgTimes]
  apply avgMono
  intro x
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    ((remaining rules fuel q z d m r b V).low _ hi) ((Y x).low _ he))
  rw [←amountScale]
  refine le_trans ?_ (finalCost (ok x i hi e he) T cap)
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => finalNN ..)

#print axioms terminalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
