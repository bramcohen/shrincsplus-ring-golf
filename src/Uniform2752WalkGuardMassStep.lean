import Uniform2752WalkGuardLiveReject
import Uniform2752WalkGuardProjTotal
import Uniform2752WalkGuardSpillTotal
import Uniform2752WalkGuardUpSum
import Uniform2752WalkGuardAgeBounds

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard, the step bound
`M_{j+1} ≤ M_j + 2^80` (`mass_next_le`). The mass of step `j+1` is the live entries, the rejected
entries, and the rounded-up projection and spill (`Setup.old`). Scaled by `P = 2^500` the live and
rejected entries are at most the row fee dots plus `2^17·20·P` (`live_reject`), the dots are at most
`∑_k U_k low_k + 2^17·2^58·P` (`out_low`), the projection is at most `∑ old_j · P` (`proj_total`)
and the spill at most `∑_k U_k high_k` (`spill_total`), with `U_k` the live column weights; the
rounding adds `2 (q+1) P` (`up_sum_le`), and `low_k + high_k ≤ P` (`low_add_high`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem mass_next_le (s : Setup) (j : Nat) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k)
    (hen : ∀ o ∈ rowsAt s.q, o.1 ≤ 9 →
      Flow.enough (Flow.sample (s.state j) s.q (Setup.age s.u j).1 (Setup.age s.u j).2)
        (bounds (s.stage j)) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 = true)
    (hw : ∀ l, 9 < l → gross (eligible (s.state j)) s.q l = 0) :
    mass s (j + 1) ≤ mass s j + 2 ^ 80 := by
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  have hlr := live_reject (s.state j) s.q (Setup.age s.u j).1 (Setup.age s.u j).2 s.late
    (s.stage j) hq hen
  have hol := out_low s j (Setup.age s.u j).1 (Setup.age s.u j).2 (s.stage j) hq ha ha2 hb hm hcube
  have hpt := proj_total s.q (s.stage j) (s.old j) hq hcube
  have hup1 := up_sum_le (s.q + 1) (fun k => projection s.q 26 (s.stage j) (s.old j) k)
  have hlow : ∀ k ∈ range (s.q + 1),
      gross (eligible (s.state j)) s.q k * (lowSum (s.stage j) s.q k + highSum (s.stage j) s.q k) ≤
        gross (eligible (s.state j)) s.q k * 2 ^ 500 := fun k hk =>
    Nat.mul_le_mul_left _ (low_add_high (s.stage j) s.q k hq (by have := Finset.mem_range.mp hk; omega)
      (hcube k (by have := Finset.mem_range.mp hk; omega)))
  have hsp : 2 ^ 500 * ∑ k ∈ range (s.q + 1),
        up (spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k) (2 ^ 500) 1 ≤
      ∑ l ∈ range (s.q + 1), gross (eligible (s.state j)) s.q l * highSum (s.stage j) s.q l +
        (s.q + 1) * 2 ^ 500 := by
    by_cases hq9 : 9 < s.q
    · have hst := spill_total s.q (s.stage j) (gross (eligible (s.state j)) s.q) hq hq9 hw
      have hup2 := up_sum_le (s.q + 1)
        (fun k => spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k)
      beta_reduce at hup2
      exact Nat.le_trans hup2 (Nat.add_le_add_right hst _)
    · have hz0 : ∀ k, up (spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k)
          (2 ^ 500) 1 = 0 := by
        intro k
        have hz : spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k = 0 := by
          unfold spill
          rw [if_pos (by omega)]
        rw [hz]
        unfold up
        exact Nat.div_eq_of_lt (by have := Nat.two_pow_pos 500; omega)
      simp only [hz0, Finset.sum_const_zero, Nat.mul_zero]
      exact Nat.zero_le _
  simp only [acc_eq] at hlr hol
  beta_reduce at hup1 hlr hol hpt
  have hTH : ∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k *
        lowSum (s.stage j) s.q k +
      ∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k * highSum (s.stage j) s.q k ≤
      (∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k) * 2 ^ 500 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
      (Finset.sum_le_sum hlow)
    rw [Nat.mul_add]
  have hc := Nat.mul_le_mul_right (2 ^ 500) (step_const s.q hq)
  have hmass : mass s (j + 1) = ∑ k ∈ range (s.q + 1), gross (eligible (s.state (j + 1))) s.q k +
      (∑ k ∈ range (s.q + 1), gross (reject (s.state (j + 1)) (s.rank j (s.state j))) s.q k +
      (∑ k ∈ range (s.q + 1), up (projection s.q 26 (s.stage j) (s.old j) k) (2 ^ 500) 1 +
       ∑ k ∈ range (s.q + 1),
        up (spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k) (2 ^ 500) 1)) := by
    unfold mass
    simp only [acc_eq, Setup.old, transfer, Finset.sum_add_distrib]
  have hmass0 : mass s j = ∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k +
      ∑ k ∈ range (s.q + 1), s.old j k := by
    unfold mass
    simp only [acc_eq, Finset.sum_add_distrib]
  rw [hmass, hmass0]
  exact mass_arith _ _ _ _ _ _ _ _ _ _ _ _ (Nat.two_pow_pos _) hlr hol hup1 hpt hsp hTH hc

#print axioms mass_next_le
end WarmCore.Intake.Light
