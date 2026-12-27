import Uniform2752WalkGuardHTerm
import Uniform2752WalkGuardCube16B1
import Uniform2752WalkGuardSample

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: everything one input row
`(k,i,g₀,F,G₀)` contributes at a fixed entrant count `n`. With `S_t` the feed multipliers summed
over `h`, the sample value `s_t = Flow.sample … (n-t)` (independent of `h`) and the packet bound
`β_t = Packet.bound (A (k+n) n t) (k+n)`,
`∑_{t ≤ n} S_t s_t β_t ≤ wsum · C(q-k-i, n) 4^n · packetSum A k n + ∑_{t ≤ n} S_t β_t`
(`input_term`): the exact term of (4) before the sum over `n`, plus one multiplier per ceiling. -/
namespace WarmCore.Intake.Light
open Polynomial Token

theorem input_term (W : Occupancy) (A : WarmCore.Cube) (q a b k i g0 F G0 n : Nat)
    (ha : 1 ≤ a) (hG : G0 ≤ g0) (hb : b ≤ 4 * a) (hp : k + i + g0 ≤ q)
    (hfit : foldAge W q a b 1 k i g0 F G0 < large) :
    ∑ t ∈ Finset.range (n + 1),
        accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
          (min t 1 + 1) * Flow.sample W q a b k i g0 F G0 (n - t) *
          Packet.bound (A (k + n) n t) (k + n) ≤
      wsum W q k i g0 F G0 * ((q - (k + i)).choose n * 4 ^ n) * packetSum A k n +
      ∑ t ∈ Finset.range (n + 1),
        accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
          (min t 1 + 1) * Packet.bound (A (k + n) n t) (k + n) := by
  have hd : 0 < a ^ (q - (k + i + g0)) := pow_pos (by omega) _
  have hps : packetSum A k n = ∑ t ∈ Finset.range (n + 1), Packet.bound (A (k + n) n t) (k + n) := by
    unfold packetSum
    exact acc_eq _ _
  rw [hps, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have htn : t ≤ n := by have := Finset.mem_range.mp ht; omega
  generalize hS : accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
    (min t 1 + 1) = S
  have h1 := hterm_le W q a b k i g0 F G0 n t hG hb hp htn
  rw [hS] at h1
  have h2 := sample_ceil_le W q a b k i g0 F G0 (n - t) ha hfit
  generalize Flow.sample W q a b k i g0 F G0 (n - t) = s at h2 ⊢
  generalize (foldPoly W q a b k i g0 F G0).coeff (n - t) = c at h1 h2
  generalize a ^ (q - (k + i + g0)) = d at hd h1 h2
  generalize wsum W q k i g0 F G0 = w at h1 ⊢
  generalize (q - (k + i)).choose n * 4 ^ n = X at h1 ⊢
  generalize Packet.bound (A (k + n) n t) (k + n) = β
  have e1 : S * (c / d) * d ≤ S * c := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self c d)
  have e2 : S * (c / d) * d ≤ w * X * d := by
    refine Nat.le_trans e1 (Nat.le_trans h1 ?_)
    apply Nat.le_of_eq
    rw [Nat.mul_assoc, Nat.mul_comm X d]
  have h3 : S * (c / d) ≤ w * X := Nat.le_of_mul_le_mul_right e2 hd
  have h4 : S * s ≤ w * X + S := by
    have : S * s ≤ S * (c / d + 1) := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  calc S * s * β ≤ (w * X + S) * β := Nat.mul_le_mul_right _ h4
    _ = w * X * β + S * β := Nat.add_mul _ _ _

#print axioms input_term
end WarmCore.Intake.Light
