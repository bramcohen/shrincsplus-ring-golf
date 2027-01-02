import Uniform2752WalkGuardFit
import Uniform2752WalkGuardRowEnough
import Uniform2752WalkGuardAgeBounds
import Uniform2752WalkGuardReindex
import Uniform2752WalkGuardSpillTotal
import Uniform2752WalkGuardOutLow
import Uniform2752WalkGuardInputLow
import Uniform2752WalkGuardRemBound
import Uniform2752WalkGuardWsumK
import Uniform2752WalkGuardRowCard
import Uniform2752WalkGuardMass
import Uniform2752WalkGuardLiveReject
import Uniform2752WalkGuardUpSum
namespace WarmCore.Intake.Light
section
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
end
section
open Finset Token

/-- The spill share of inequality (2): the high part for `l ≤ 9`, all of it above. -/
def highSum' (V : WarmCore.Cube) (q l : Nat) : Nat := if l ≤ 9 then highSum V q l else 2 ^ 500

theorem spill_big (q l W : Nat) (hl : 9 < l) (hl' : l ≤ q) (hq : q ≤ 28) (V : WarmCore.Cube)
    (hcube : CubeAt V l) :
    ∑ j ∈ range (q + 1), (∑ h ∈ range (min (q - l) 2 + 1), ∑ y ∈ range (q - l - min (q - l) 2 + 1),
      (if h + y < 26 ∧ j ≤ l + (h + y) then
        W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0)) ≤
      W * 2 ^ 500 := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (proj_col q l W hl' hq V hcube)
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro y _
  have h9 : 9 < l + (h + y) := by omega
  simp only [h9, if_true]

theorem spill_all (q : Nat) (V : WarmCore.Cube) (w : Nat → Nat) (hq : q ≤ 28)
    (hcube : ∀ l, l ≤ 28 → CubeAt V l) :
    ∑ j ∈ range (q + 1), spill q V w j ≤ ∑ l ∈ range (q + 1), w l * highSum' V q l := by
  by_cases hq9 : 9 < q
  · unfold spill
    simp only [show ¬ q ≤ 9 by omega, if_false, addN_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h9 : l ≤ 9
    · simp only [highSum', h9, if_true]
      exact spill_col q l (w l) h9 hq9 hq V (by omega)
    · simp only [highSum', h9, if_false]
      exact spill_big q l (w l) (by omega) (by omega) hq V (hcube l (by omega))
  · unfold spill
    simp only [show q ≤ 9 by omega, if_true]
    simp
end
section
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
end
section
open Finset Token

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
end
end WarmCore.Intake.Light
