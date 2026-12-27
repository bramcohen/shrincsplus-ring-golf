import Uniform2752WalkGuardOutSum
import Uniform2752WalkGuardCubeSum

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: one input row against all the steps
that can charge it. For a valid input row `(k,i,g₀,F,G₀)` with `k ≤ 9`, the charged terms over the
steps `(n,t,h)` with `k+n ≤ q` sum to at most `wsum · 2^500` plus a remainder of one multiplier per
sample ceiling (`input_sum_le`): `input_term` for each `n ≤ min (9-k) q`, then `cube_input` for the
sum over `n`. Rows with `k > 9` charge nothing. -/
namespace WarmCore.Intake.Light
open Finset Token

/-- The feed multipliers `∑_h C(G₀,h) 4^h C(g₀-G₀,t-h) 2^(t-h)` at step `t`. -/
def mulSum (G0 g0 t : Nat) : Nat :=
  accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h))) (min t 1 + 1)

theorem input_sum_le (W : Occupancy) (A : WarmCore.Cube) (q a b k i g0 F G0 : Nat) (hq : q ≤ 28)
    (hι : (k, i, g0, F, G0) ∈ rowsAt q) (ha : 1 ≤ a) (hb : b ≤ 4 * a)
    (hfit : foldAge W q a b 1 k i g0 F G0 < large) (hcube : CubeAt A k) :
    ∑ s ∈ (stepsAt q).filter (fun s => k + s.1 ≤ q),
        charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) ≤
      wsum W q k i g0 F G0 * 2 ^ 500 +
        ∑ n ∈ range (min (9 - k) (q - k) + 1), ∑ t ∈ range (n + 1),
          mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) := by
  simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hι
  by_cases hk : k ≤ 9
  · have hLq : min (9 - k) (q - k) ≤ q := by omega
    have h1 : ∑ s ∈ (stepsAt q).filter (fun s => s.1 ≤ min (9 - k) (q - k)),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) =
        ∑ s ∈ (stepsAt q).filter (fun s => k + s.1 ≤ q),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) := by
      apply Finset.sum_subset
      · intro s hs
        simp only [Finset.mem_filter, stepsAt, Finset.mem_product, Finset.mem_range] at hs ⊢
        omega
      · rintro ⟨n, t, h⟩ hs hn
        simp only [Finset.mem_filter] at hs hn
        obtain ⟨hs1, hs2⟩ := hs
        have hn9 : ¬ k + n ≤ 9 := by
          intro h9
          exact hn ⟨hs1, by omega⟩
        simp only [charge, if_neg hn9]
    have hb2 := bridge_steps q (min (9 - k) (q - k)) hLq
      (fun s => charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s))
    refine Nat.le_trans (Nat.le_of_eq (h1.symm.trans hb2.symm)) ?_
    have step : ∀ n, n < min (9 - k) (q - k) + 1 →
        ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), (n, t, h)) ≤
        wsum W q k i g0 F G0 * ((q - (k + i)).choose n * 4 ^ n * packetSum A k n) +
          ∑ t ∈ range (n + 1), mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) := by
      intro n hn
      have hn9 : k + n ≤ 9 := by omega
      have e := input_term W A q a b k i g0 F G0 n ha hι.2.2.2 hb hι.2.1 hfit
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans e (Nat.le_of_eq ?_))
      · apply Finset.sum_congr rfl
        intro t _
        simp only [charge, if_pos hn9, mulSum, acc_eq, Finset.sum_mul]
      · simp only [Nat.mul_assoc, mulSum]
    refine Nat.le_trans (Finset.sum_le_sum (fun n hn => step n (Finset.mem_range.mp hn))) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc := cube_input A q k i (min (9 - k) (q - k) + 1) hq (by omega) (by omega) hcube
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    apply Finset.sum_eq_zero
    rintro ⟨n, t, h⟩ _
    simp only [charge]
    rw [if_neg (by omega)]

#print axioms input_sum_le
end WarmCore.Intake.Light
