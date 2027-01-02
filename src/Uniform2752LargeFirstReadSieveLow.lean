import Uniform2752LargeFirstReadSievePeak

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

theorem low_price (f : ℕ) (cell : Cell r m k N c i z a b) (fuel : 7-i ≤ z+f)
    (start : z ≤ 7-i) (t : ℕ) (lo : z ≤ t) (hi : t ≤ k) :
    levelValue r m k N c i t ≤
      ((levelsLow i k (divisor N) f z a b).getD (min t (7-i)-z) 0 : ℚ) / SCALE := by
  induction f generalizing z a b with
  | zero =>
    rw [levelsLow,show min t (7-i)-z = 0 by omega]
    exact top_price k cell (by omega) (by intros; omega) t (by omega)
  | succ f ih =>
    rw [levelsLow]
    by_cases live : i+z < CUT
    case neg =>
      rw [if_neg live]
      unfold CUT at live
      rw [show min t (7-i)-z = 0 by omega]
      exact top_price k cell (by omega) (by intros; omega) t (by omega)
    rw [if_pos live]
    dsimp only
    unfold CUT at live
    by_cases now : t = z
    · subst t
      rw [show min z (7-i)-z = 0 by omega]
      split <;> exact cell.round SCALE (by unfold SCALE; positivity)
    rw [if_neg (show ¬ k < z+1 by omega),
      show min t (7-i)-z = min t (7-i)-(z+1)+1 by omega,
      show k+1-(z+1) = k-z by omega]
    exact ih cell.step (by omega) (by omega) (by omega)

#print axioms low_price
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
