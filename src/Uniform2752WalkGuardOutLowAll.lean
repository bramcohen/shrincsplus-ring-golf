import Uniform2752WalkGuardOutLow
import Uniform2752WalkGuardInputLow
import Uniform2752WalkGuardRemBound
import Uniform2752WalkGuardWsumK
import Uniform2752WalkGuardRowCard
import Uniform2752WalkGuardFit
import Uniform2752WalkGuardMass

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2–3.3 and §4.2 of the note Uniform2754WorkerThreeWalkGuard: `out_low` with the low
part of inequality (2) counted only for the columns `k ≤ 9` that feed fees (`lowSum'`), as the
rows with `l > 9` are not priced. For `k > 9` the whole of (2) is left for the spill. -/
namespace WarmCore.Intake.Light
open Finset Token

/-- The low part of inequality (2) for the columns that feed fees, and none above column 9. -/
def lowSum' (A : WarmCore.Cube) (q k : Nat) : Nat := if k ≤ 9 then lowSum A q k else 0

theorem out_low' (s : Setup) (j a b : Nat) (A : WarmCore.Cube) (hq : s.q ≤ 28)
    (ha : 1 ≤ a) (ha2 : a ≤ 2016) (hb : b ≤ 2 * a) (hm : mass s j < 2 ^ 192)
    (hcube : ∀ k, k ≤ 28 → CubeAt A k) :
    ∑ o ∈ rowsAt s.q, (if o.1 ≤ 9 then
        Intake.dot o.1 (Intake.entries (Flow.sample (s.state j) s.q a b) o.1 o.2.1 o.2.2.1
          o.2.2.2.1 o.2.2.2.2) (bounds A o.1)
      else 0) ≤
      accumulate (fun k => gross (eligible (s.state j)) s.q k * lowSum' A s.q k) (s.q + 1) +
        2 ^ 17 * (2 ^ 58 * 2 ^ 500) := by
  refine Nat.le_trans (out_sum_le s.q (Flow.sample (s.state j) s.q a b) A hq) ?_
  rw [← sum_prod_filter (rowsAt s.q) (stepsAt s.q) (fun ι st => ι.1 + st.1 ≤ s.q)
    (fun ι st => charge (Flow.sample (s.state j) s.q a b) A (ι, st))]
  have per : ∀ ι ∈ rowsAt s.q,
      ∑ st ∈ (stepsAt s.q).filter (fun st => ι.1 + st.1 ≤ s.q),
        charge (Flow.sample (s.state j) s.q a b) A (ι, st) ≤
      wsum (s.state j) s.q ι.1 ι.2.1 ι.2.2.1 ι.2.2.2.1 ι.2.2.2.2 * lowSum' A s.q ι.1 +
        2 ^ 58 * 2 ^ 500 := by
    rintro ⟨k, i, g0, F, G0⟩ hι
    have hι' := hι
    simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hι'
    have hkq : k ≤ 28 := by omega
    by_cases hk : k ≤ 9
    · have h1 := input_sum_low (s.state j) A s.q a b k i g0 F G0 hq hι ha (by omega)
        (fit_of_mass s j k i g0 F G0 a b hq (by omega) (by omega) (by omega) ha ha2 hb hm)
        (hcube k hkq)
      have h2 := rem_le A s.q k g0 G0 hk hq (by omega) (by omega) (hcube k hkq)
      have e : lowSum' A s.q k = lowSum A s.q k := by simp [lowSum', hk]
      rw [e]
      exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      apply Finset.sum_eq_zero
      rintro ⟨n, t, h⟩ _
      simp only [charge]
      rw [if_neg (by omega)]
  refine Nat.le_trans (Finset.sum_le_sum per) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hw := wsum_regroup (s.state j) s.q (lowSum' A s.q)
  have hc := rowsAt_card s.q hq
  exact Nat.add_le_add hw (Nat.mul_le_mul_right _ hc)

#print axioms out_low'
end WarmCore.Intake.Light
