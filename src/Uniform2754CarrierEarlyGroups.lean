import Uniform2754CarrierEarlySlice

/-! The day-24 and day-20 constant terms, summed over the three
demand intervals, pay one center subtotal. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
open Finset _root_.Uniform2754.CarrierEarly
noncomputable section
set_option maxHeartbeats 2000000

def groups (T : Table) (i h H : ℕ) :=
  (∑ z ∈ Fourth.states i h 0 5, T z) +
    (∑ z ∈ Fourth.states i h 6 12, T z) +
    ∑ z ∈ Fourth.states i h 13 H, T z

theorem groups_eq (T : Table) (Z : Finset Census) (q i H : ℕ) (hi : i ≤ q) (hq : q ≤ H)
    (slice : ∀ z, z ∈ Z ↔ z.load=q) :
    (∑ z ∈ Z.filter (fun z => z.centers=i), T z) = groups T i (q-i) H := by
  let Y := Z.filter (fun z => z.centers=i)
  have eq (a b : ℕ) : Fourth.states i (q-i) a b =
      Y.filter (fun z => a ≤ Moments.demand z ∧ Moments.demand z ≤ b) := by
    ext z
    simp only [Y,mem_filter,slice,Fourth.mem_states,Nat.add_sub_of_le hi,and_assoc]
    tauto
  unfold groups
  conv_rhs => simp only [eq,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hl := (slice z).mp (mem_filter.mp hz).1
  have le : Moments.demand z ≤ H := by unfold Census.load at hl; unfold Moments.demand; omega
  split_ifs <;> first | omega | simp

theorem day24 (T : Table) (i h H : ℕ) :
    groups T i h H = TwoPool.tableMoment T i h 0 5 0 0 +
      TwoPool.tableMoment T i h 6 12 0 0 + TwoPool.tableMoment T i h 13 H 0 0 := by
  simp only [groups,moment_zero]

theorem day20 (T : Table) (i h H : ℕ) :
    groups T i h H = (Fourth.output (Fourth.states i h 0 5) T).coeff 0 +
      (Fourth.output (Fourth.states i h 6 12) T).coeff 0 +
      (Fourth.output (Fourth.states i h 13 H) T).coeff 0 := by
  simp only [groups,output_zero]

theorem paid (Z : Finset Census) (T : Table) (q H : ℕ) (hq : q ≤ H)
    (slice : ∀ z, z ∈ Z ↔ z.load=q) (cs : List ℕ)
    (mass : ∀ i ≤ q, groups T i (q-i) H ≤ (amount (cs[q]?.getD 0) i : ℚ) / 2^144)
    (target : ℚ) (cost : subtotal cs q ≤ target) :
    (∑ z ∈ Z, T z / (z.centers.factorial : ℚ)) ≤ target := by
  refine (project Z T q cs (fun z => (slice z).mp) ?_).trans cost
  intro i hi
  rw [groups_eq T Z q i H hi hq slice]
  exact mass i hi

#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
