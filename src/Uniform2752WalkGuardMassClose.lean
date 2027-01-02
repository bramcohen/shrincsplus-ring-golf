import Uniform2752WalkGuardFit
import Uniform2752WalkGuardRowEnough
import Uniform2752WalkGuardAgeBounds
import Uniform2752WalkGuardReindex
import Uniform2752WalkGuardLiveReject
import Uniform2752WalkGuardOutLowAll
import Uniform2752WalkGuardSpillAll
import Uniform2752WalkGuardUpSum

namespace WarmCore.Intake.Light
open Finset Token


theorem enough_of_mass (s : Setup) (j : Nat) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k) :
    ∀ o ∈ rowsAt s.q, o.1 ≤ 9 →
      Flow.enough (Flow.sample (s.state j) s.q (Setup.age s.u j).1 (Setup.age s.u j).2)
        (bounds (s.stage j)) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 = true := by
  intro o ho h9
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
  exact row_enough s j _ _ (s.stage j) hq ha ha2 hb hm hcube o.1 o.2.1 o.2.2.1 o.2.2.2.1
    o.2.2.2.2 h9 (by omega) (by omega) (by omega)

theorem test_of_mass (s : Setup) (j : Nat) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k) :
    s.test j = true := by
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  unfold Setup.test guards
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  intro l hl i hi g hg F hF G hG
  refine ⟨fit_of_mass s j l i g F G _ _ hq (by omega) (by omega) (by omega) ha ha2 hb hm, ?_⟩
  by_cases h9 : 9 < l
  · exact Or.inl h9
  · exact Or.inr (row_enough s j _ _ (s.stage j) hq ha ha2 hb hm hcube l i g F G (by omega)
      (by omega) (by omega) (by omega))

theorem low_high_le (A : WarmCore.Cube) (q k : Nat) (hq : q ≤ 28) (hk : k ≤ 28)
    (hcube : CubeAt A k) : lowSum' A q k + highSum' A q k ≤ 2 ^ 500 := by
  by_cases h9 : k ≤ 9
  · simp only [lowSum', highSum', h9, if_true]
    exact low_add_high A q k hq hk hcube
  · simp only [lowSum', highSum', h9, if_false, Nat.zero_add]
    exact Nat.le_refl _

theorem mass_next_all (s : Setup) (j : Nat) (hq : s.q ≤ 28)
    (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k) :
    mass s (j + 1) ≤ mass s j + 2 ^ 80 := by
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  have hen := enough_of_mass s j hq hu hm hcube
  have hlr := live_reject (s.state j) s.q (Setup.age s.u j).1 (Setup.age s.u j).2 s.late
    (s.stage j) hq hen
  have hol := out_low' s j (Setup.age s.u j).1 (Setup.age s.u j).2 (s.stage j) hq ha ha2 hb hm
    hcube
  have hpt := proj_total s.q (s.stage j) (s.old j) hq hcube
  have hup1 := up_sum_le (s.q + 1) (fun k => projection s.q 26 (s.stage j) (s.old j) k)
  have hlow : ∀ k ∈ range (s.q + 1),
      gross (eligible (s.state j)) s.q k *
          (lowSum' (s.stage j) s.q k + highSum' (s.stage j) s.q k) ≤
        gross (eligible (s.state j)) s.q k * 2 ^ 500 := fun k hk =>
    Nat.mul_le_mul_left _ (low_high_le (s.stage j) s.q k hq
      (by have := Finset.mem_range.mp hk; omega)
      (hcube k (by have := Finset.mem_range.mp hk; omega)))
  have hsp : 2 ^ 500 * ∑ k ∈ range (s.q + 1),
        up (spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k) (2 ^ 500) 1 ≤
      ∑ l ∈ range (s.q + 1), gross (eligible (s.state j)) s.q l * highSum' (s.stage j) s.q l +
        (s.q + 1) * 2 ^ 500 := by
    have hst := spill_all s.q (s.stage j) (gross (eligible (s.state j)) s.q) hq hcube
    have hup2 := up_sum_le (s.q + 1)
      (fun k => spill s.q (s.stage j) (gross (eligible (s.state j)) s.q) k)
    beta_reduce at hup2
    exact Nat.le_trans hup2 (Nat.add_le_add_right hst _)
  simp only [acc_eq] at hlr hol
  beta_reduce at hup1 hlr hol hpt
  have hTH : ∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k *
        lowSum' (s.stage j) s.q k +
      ∑ k ∈ range (s.q + 1), gross (eligible (s.state j)) s.q k * highSum' (s.stage j) s.q k ≤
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

theorem mass_all (s : Setup) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hcube : ∀ j, j < 6 → ∀ k, k ≤ 28 → CubeAt (s.stage j) k)
    (seed : 16 * mass s 0 ≤ 15 * 2 ^ 192 + 16 * 2 ^ 80) :
    ∀ j, j ≤ 6 → 16 * mass s j ≤ 15 * 2 ^ 192 + 16 * (j + 1) * 2 ^ 80 := by
  intro j
  induction j with
  | zero =>
    intro _
    generalize (2 : Nat) ^ 80 = E at *
    generalize (2 : Nat) ^ 192 = D at *
    omega
  | succ n ih =>
    intro h
    have a := ih (by omega)
    have hm : mass s n < 2 ^ 192 := by
      have c : 16 * (n + 1) * 2 ^ 80 ≤ 16 * 7 * 2 ^ 80 := by
        apply Nat.mul_le_mul_right
        omega
      have d : 16 * 7 * 2 ^ 80 < 2 ^ 192 := by decide
      generalize (2 : Nat) ^ 80 = E at *
      generalize (2 : Nat) ^ 192 = D at *
      omega
    have b := mass_next_all s n hq hu hm (hcube n (by omega))
    generalize (2 : Nat) ^ 80 = E at *
    generalize (2 : Nat) ^ 192 = D at *
    have e : 16 * (n + 1 + 1) * E = 16 * (n + 1) * E + 16 * E := by
      rw [show 16 * (n + 1 + 1) = 16 * (n + 1) + 16 by omega, Nat.add_mul]
    omega

theorem tests_all (s : Setup) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hcube : ∀ j, j < 6 → ∀ k, k ≤ 28 → CubeAt (s.stage j) k)
    (seed : 16 * mass s 0 ≤ 15 * 2 ^ 192 + 16 * 2 ^ 80) :
    ∀ j, j < 6 → s.test j = true := by
  intro j hj
  have h := mass_all s hq hu hcube seed j (by omega)
  have hm : mass s j < 2 ^ 192 := by
    have c : 16 * (j + 1) * 2 ^ 80 ≤ 16 * 7 * 2 ^ 80 := by
      apply Nat.mul_le_mul_right
      omega
    have d : 16 * 7 * 2 ^ 80 < 2 ^ 192 := by decide
    generalize (2 : Nat) ^ 80 = E at *
    generalize (2 : Nat) ^ 192 = D at *
    omega
  exact test_of_mass s j hq hu hm (hcube j hj)

end WarmCore.Intake.Light
