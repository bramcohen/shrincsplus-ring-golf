import Uniform2752WalkGuardProjTotal
import Uniform2752WalkGuardSpillSplit

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: the live entries spill to the later
columns by `spill`, but only through the degrees `n = h + y` with `9 < l + n`. Summed over all
targets `j`, one live column `l ≤ 9` of weight `W` contributes at most `W · highSum V q l`, the
high part of inequality (2) (`spill_col`); hence `spill_total`:
`∑_{j ≤ q} spill q V w j ≤ ∑_{l ≤ q} w l · highSum V q l` when the weight vanishes above column
9 (the clipped state keeps only `k + i ≤ 9`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem spill_col (q l W : Nat) (hl : l ≤ 9) (hq9 : 9 < q) (hq : q ≤ 28) (V : WarmCore.Cube)
    (hl' : l ≤ q) :
    ∑ j ∈ range (q + 1), (∑ h ∈ range (min (q - l) 2 + 1), ∑ y ∈ range (q - l - min (q - l) 2 + 1),
      (if h + y < 26 ∧ j ≤ l + (h + y) then
        W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0)) ≤
      W * highSum V q l := by
  rw [Finset.sum_comm]
  have step : ∀ h ∈ range (min (q - l) 2 + 1),
      ∑ j ∈ range (q + 1), (∑ y ∈ range (q - l - min (q - l) 2 + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then
          W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0)) =
      ∑ y ∈ range (q - l - min (q - l) 2 + 1), ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then
          W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0) :=
    fun h _ => Finset.sum_comm
  rw [Finset.sum_congr rfl step]
  have hy : ∀ h ∈ range (min (q - l) 2 + 1), ∀ y ∈ range (q - l - min (q - l) 2 + 1),
      ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then
          W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0) ≤
      W * (if h + y < 26 then
        share (q - l) h y * (if 9 < l + (h + y) then packetSum V l (h + y) else 0) else 0) := by
    intro h hh y hy
    have hh' := Finset.mem_range.mp hh
    have hy' := Finset.mem_range.mp hy
    by_cases h26 : h + y < 26
    · by_cases h9 : 9 < l + (h + y)
      · simp only [h26, h9, true_and, if_true]
        rw [← Finset.sum_filter, ← Finset.mul_sum, Nat.mul_assoc]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        refine Nat.le_trans (Finset.sum_le_sum_of_subset ?_) (top_sum_le V l (h + y))
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
      · refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
        intro j _
        simp only [h9, if_false, Nat.mul_zero, ite_self]
    · refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
      intro j _
      simp only [h26, false_and, if_false]
  have h2 : ∀ h ∈ range (min (q - l) 2 + 1),
      ∑ y ∈ range (q - l - min (q - l) 2 + 1), ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then
          W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0) ≤
      W * ∑ y ∈ range (q - l - min (q - l) 2 + 1),
        (if h + y < 26 then
          share (q - l) h y * (if 9 < l + (h + y) then packetSum V l (h + y) else 0) else 0) := by
    intro h hh
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (hy h hh)
  refine Nat.le_trans (Finset.sum_le_sum h2) ?_
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  have hsplit := split_le (q - l) (min (q - l) 2 + 1) (q - l - min (q - l) 2 + 1) (min 25 (28 - l))
    (fun h y hh hy h26 => by omega) (fun n => if 9 < l + n then packetSum V l n else 0)
  refine Nat.le_trans hsplit ?_
  have e : highSum V q l = ∑ n ∈ range (min 25 (28 - l) + 1),
      (if 9 < l + n then (28 - l).choose n * 4 ^ n * packetSum V l n else 0) := by
    unfold highSum
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [e]
  apply Finset.sum_le_sum
  intro n hn
  rw [← Finset.sum_mul]
  by_cases h9 : 9 < l + n
  · simp only [h9, if_true]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (share_sum_le (q - l) n)) ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose n (by omega)))
  · simp only [h9, if_false, Nat.mul_zero]
    exact Nat.le_refl _

theorem spill_total (q : Nat) (V : WarmCore.Cube) (w : Nat → Nat) (hq : q ≤ 28) (hq9 : 9 < q)
    (hw : ∀ l, 9 < l → w l = 0) :
    ∑ j ∈ range (q + 1), spill q V w j ≤ ∑ l ∈ range (q + 1), w l * highSum V q l := by
  unfold spill
  simp only [show ¬ q ≤ 9 by omega, if_false, addN_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l hl
  have hl' := Finset.mem_range.mp hl
  by_cases h9 : l ≤ 9
  · exact spill_col q l (w l) h9 hq9 hq V (by omega)
  · rw [hw l (by omega)]
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
    intro j _
    refine Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun y _ => ?_))
    simp

#print axioms spill_col
#print axioms spill_total
end WarmCore.Intake.Light
