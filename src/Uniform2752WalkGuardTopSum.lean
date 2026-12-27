import Uniform2752WalkGuardSums
import Uniform2752WalkGuardCube16B1

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: the spill and projection amounts of
a source column are charged through `top`, the largest packet amount over the `t` steps. The
amounts of one target `j` over all targets `j ≤ l + n` add up to at most the packet bound summed
over `t`, which is the cube sum `packetSum A l n` of inequality (2) (`top_sum_le`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem peakN_le (f : Nat → Nat) (m : Nat) : peakN f m ≤ ∑ t ∈ range m, f t := by
  induction m with
  | zero => simp [peakN]
  | succ m ih =>
    rw [peakN, Finset.sum_range_succ]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

theorem bound_eq_sum (v L : Nat) :
    WarmCore.Packet.bound v L =
      ∑ j ∈ range (L + 1), (amount v (2 * j) + (if j = L then 0 else amount v (2 * j + 1))) := by
  unfold WarmCore.Packet.bound WarmCore.Packet.entries
  simp only [acc_eq, one_pow, mul_one]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = L
  · simp [hj]
  · simp [hj]

theorem top_sum_le (D : WarmCore.Cube) (l n : Nat) :
    ∑ j ∈ range (l + n + 1), top D l n j ≤ packetSum D l n := by
  have h1 : ∀ j, top D l n j ≤ ∑ t ∈ range (n + 1),
      (amount (D (l + n) n t) (2 * j) +
        (if j = l + n then 0 else amount (D (l + n) n t) (2 * j + 1))) := fun j =>
    peakN_le _ _
  refine Nat.le_trans (Finset.sum_le_sum (fun j _ => h1 j)) ?_
  rw [Finset.sum_comm]
  unfold packetSum
  rw [acc_eq]
  apply Nat.le_of_eq
  apply Finset.sum_congr rfl
  intro t _
  rw [bound_eq_sum]

#print axioms top_sum_le
end WarmCore.Intake.Light
