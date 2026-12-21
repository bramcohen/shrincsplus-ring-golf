import Uniform2754IncompleteForestPolynomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

def totalWeight (g : ℤ) (h : ℕ) (w : Spot → ℕ) :=
  ∑ z ∈ slotsHere g h, (1+w z)

theorem packedBound (g : ℤ) (h : ℕ) (d : ℤ) (w : Spot → ℕ) (c : ℕ)
    (l y : ℤ) (need : Bool) :
    packed g h d w 1 c l y need ≤ totalWeight g h w ^ c := by
  induction c generalizing l y need with
  | zero =>
    rw [packed,pow_zero]
    split <;> simp
  | succ c ih =>
    rw [packed,pow_succ]
    calc
      _ ≤ ∑ z ∈ moves g h d l y, totalWeight g h w ^ c * (1+w z) := by
        apply sum_le_sum
        intro i _
        rw [mul_one]
        exact Nat.mul_le_mul_right _ (ih _ _ _)
      _ ≤ _ := by
        rw [←mul_sum]
        apply Nat.mul_le_mul_left
        exact sum_le_sum_of_subset (filter_subset _ _)

theorem packedRoom {g d : ℤ} {h c cap x : ℕ} {w : Spot → ℕ} (hc : c ≤ cap)
    (room : (totalWeight g h w + 1)^cap < x) (l y : ℤ) (need : Bool) :
    packed g h d w 1 c l y need < x := by
  refine lt_of_le_of_lt (packedBound _ _ _ _ _ _ _ _) (lt_of_le_of_lt ?_ room)
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hc)

#print axioms packedRoom
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
