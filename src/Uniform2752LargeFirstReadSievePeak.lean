import Uniform2752InteriorBandLevelRound
import Uniform2752InteriorBandSieveUpperRef

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (SCALE CUT levelsTop levelsLow levels)
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
variable {r m k N c i z a b : ℕ}

theorem top_price (f : ℕ) (cell : Cell r m k N c i z a b) (fuel : k ≤ z+f)
    (before : ∀ j, 7-i ≤ j → j < z → ratioDen N j ≤ ratioNum k i j)
    (t : ℕ) (sat : 7 ≤ i+t) :
    levelValue r m k N c i t ≤ (levelsTop i k (divisor N) f z a b : ℚ) / SCALE := by
  induction f generalizing z a b with
  | zero =>
    have stop : ratioNum k i z ≤ ratioDen N z := by
      simp [ratioNum,Nat.sub_eq_zero_of_le (show k ≤ z by omega)]
    exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
  | succ f ih =>
    rw [levelsTop]
    by_cases live : z < k
    case neg =>
      rw [if_neg live]
      have stop : ratioNum k i z ≤ ratioDen N z := by
        simp [ratioNum,Nat.sub_eq_zero_of_le (not_lt.mp live)]
      exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
    rw [if_pos live]
    dsimp only
    split
    next stop => exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
    next go =>
      refine ih cell.step (by omega) ?_
      intro j hj lt
      rcases Nat.lt_or_eq_of_le (show j ≤ z by omega) with h|h
      · exact before j hj h
      subst j
      exact le_of_not_ge go

#print axioms top_price
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
