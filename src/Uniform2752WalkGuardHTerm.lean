import Uniform2752WalkGuardHSum

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the single-`t` form of `hsum_le`.
For a fixed input row `(k,i,g₀,F,G₀)` and a single `t ≤ n`, the feed multipliers summed over `h`
times the age coefficient of degree `n-t` are already at most `wsum · a^p · C(q-k-i, n) 4^n`
(`hterm_le`): one term of the sum in `hsum_le`. Inequality (2) then weights each `t` by its own
packet bound. -/
namespace WarmCore.Intake.Light
open Polynomial Token

theorem hterm_le (W : Occupancy) (q a b k i g0 F G0 n t : Nat) (hG : G0 ≤ g0) (hb : b ≤ 4 * a)
    (hp : k + i + g0 ≤ q) (ht : t ≤ n) :
    accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
          (min t 1 + 1) * (foldPoly W q a b k i g0 F G0).coeff (n - t) ≤
      wsum W q k i g0 F G0 * (a ^ (q - (k + i + g0)) * ((q - (k + i)).choose n * 4 ^ n)) := by
  refine Nat.le_trans ?_ (hsum_le W q a b k i g0 F G0 n hG hb hp)
  exact Finset.single_le_sum (f := fun t => accumulate
      (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
        (min t 1 + 1) * (foldPoly W q a b k i g0 F G0).coeff (n - t))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

#print axioms hterm_le
end WarmCore.Intake.Light
