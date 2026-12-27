import Uniform2752WalkGuardInputSum

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 and §4.2 of the note Uniform2754WorkerThreeWalkGuard: the form of `input_sum_le`
that keeps the sum over `n` instead of bounding it by `P`. For a valid input row with `k ≤ 9` the
charged terms sum to at most `wsum · low k + rem`, where
`low k = ∑_{n ≤ min (9-k) (q-k)} C(28-k,n) 4^n B(k,n)` is the part of inequality (2) with
`k + n ≤ 9` (`input_sum_low`). The complementary part `k + n > 9` is the spill, so
`low k + high k ≤ P` splits the row weight between live fees and spill. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem input_sum_low (W : Occupancy) (A : WarmCore.Cube) (q a b k i g0 F G0 : Nat) (hq : q ≤ 28)
    (hι : (k, i, g0, F, G0) ∈ rowsAt q) (ha : 1 ≤ a) (hb : b ≤ 4 * a)
    (hfit : foldAge W q a b 1 k i g0 F G0 < large) (hcube : CubeAt A k) :
    ∑ s ∈ (stepsAt q).filter (fun s => k + s.1 ≤ q),
        charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) ≤
      wsum W q k i g0 F G0 *
          (∑ n ∈ range (min (9 - k) (q - k) + 1), (28 - k).choose n * 4 ^ n * packetSum A k n) +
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
        wsum W q k i g0 F G0 * ((28 - k).choose n * 4 ^ n * packetSum A k n) +
          ∑ t ∈ range (n + 1), mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) := by
      intro n hn
      have hn9 : k + n ≤ 9 := by omega
      have e := input_term W A q a b k i g0 F G0 n ha hι.2.2.2 hb hι.2.1 hfit
      have mono : (q - (k + i)).choose n * 4 ^ n * packetSum A k n ≤
          (28 - k).choose n * 4 ^ n * packetSum A k n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose n (by omega)))
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans e ?_)
      · apply Finset.sum_congr rfl
        intro t _
        simp only [charge, if_pos hn9, mulSum, acc_eq, Finset.sum_mul]
      · rw [Nat.mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ mono) _
    refine Nat.le_trans (Finset.sum_le_sum (fun n hn => step n (Finset.mem_range.mp hn))) ?_
    exact Nat.le_of_eq (by rw [Finset.sum_add_distrib, Finset.mul_sum])
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    apply Finset.sum_eq_zero
    rintro ⟨n, t, h⟩ _
    simp only [charge]
    rw [if_neg (by omega)]

#print axioms input_sum_low
end WarmCore.Intake.Light
