import Uniform2752LargeFirstReadOrdinaryKeys

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {H N : Type} {h : ℕ} {t : Timeline} {c : Change} {B : Finset (ℕ × ℕ)}
local notation "X" => Board t c H (Keys B) N h

def fromPaid (a : ℕ × ℕ → ℚ) : X → ℚ
  | .inl (.inr (.inl i)) => a i.val
  | _ => 0

theorem fromPaid_nn {a : ℕ × ℕ → ℚ} (ha : ∀ i, 0 ≤ a i) (z : X) : 0 ≤ fromPaid a z := by
  rcases z with (i|i|i)|i
  · exact le_rfl
  · exact ha _
  · exact le_rfl
  exact le_rfl

variable [Fintype H] [Fintype N] [DecidableEq H] [DecidableEq N]

theorem incoming_sum (a : ℕ × ℕ → ℚ) (g : X → ℚ) :
    (∑ z, fromPaid a z * g z) = ∑ i : Keys B, a i.val * g (paid i) := by
  simp [Fintype.sum_sum_type,fromPaid,paid]

def increment (a : ℕ × ℕ → ℚ) (i : ℕ × ℕ) (v : Interval) :=
  a i * (leg (atPoint i.1 i.2) v).delta

theorem incoming_bound (a : ℕ × ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (D : Finset (ℕ × ℕ))
    (support : ∀ i, a i ≠ 0 → i ∈ D)
    (loc : X → Interval) (atPaid : ∀ i : Keys B, loc (paid i) = atPoint i.val.1 i.val.2)
    (z : X) (new : (loc z).continued = false) :
    (∑ v, fromPaid a v * excess loc v z) ≤
      (∑ i ∈ D, increment a i (loc z)) / 2^((loc z).finish-(loc z).start) := by
  rw [incoming_sum]
  simp only [excess,new,atPaid,Bool.false_eq_true,if_false,← mul_div_assoc,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ i : Keys B, increment a i.val (loc z)) ≤ _
  have same : (∑ i : Keys B, increment a i.val (loc z)) = ∑ i ∈ B, increment a i (loc z) :=
    sum_attach B (fun i => increment a i (loc z))
  rw [same]
  calc
    _ = ∑ i ∈ B ∩ D, increment a i (loc z) := by
      symm
      refine sum_subset inter_subset_left fun i hi no => ?_
      have eq : a i = 0 := by
        by_contra h
        exact no (mem_inter.mpr ⟨hi,support i h⟩)
      simp [increment,eq]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => mul_nonneg (ha _) (Donor.Leg.nonneg _))

#print axioms incoming_bound
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
