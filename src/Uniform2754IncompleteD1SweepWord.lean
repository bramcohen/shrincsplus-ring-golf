import Uniform2754IncompleteD1Lane
import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

namespace SweepWord
open _root_.Uniform2754.SideEval.Wide (digit affineLane digitAdd shiftDigit)
variable {w s x a y : ℕ}

def addMark (w s x a y : ℕ) :=
  x + ((y + a * (y <<< (1*w))) <<< (s*w))

def Room (w s x a y : ℕ) :=
  (∀ i, digit w i y + a * digit w i (y <<< (1*w)) < 2^w) ∧
  (∀ i, digit w i x + digit w i ((y + a * (y <<< (1*w))) <<< (s*w)) < 2^w)

theorem moveDigit (h : Room w s x a y) (c r : ℕ) :
    digit w ((c+1)*s+r) (addMark w s x a y) =
      digit w ((c+1)*s+r) x + (digit w (c*s+r) y +
        a * (if 1 ≤ c*s+r then digit w (c*s+r-1) y else 0)) := by
  have le : s ≤ (c+1)*s+r := by rw [Nat.succ_mul]; omega
  have sub : (c+1)*s+r-s = c*s+r := by rw [Nat.succ_mul]; omega
  rw [addMark,digitAdd _ h.2,shiftDigit,if_pos le,sub,affineLane h.1,shiftDigit]

def read (w s S x c r : ℕ) : ℚ :=
  if r ≤ c then (digit w (c*s+r) x : ℚ) / (S:ℚ)^r else 0

theorem readNN (w s S x c r : ℕ) : 0 ≤ read w s S x c r := by
  unfold read
  split <;> positivity

theorem readStep (h : Room w s x a y) (S c r : ℕ) :
    read w s S x (c+1) r ≤ read w s S (addMark w s x a y) (c+1) r := by
  unfold read
  rw [moveDigit h]
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
  · exact le_rfl

theorem readLe (w s S x c r : ℕ) :
    read w s S x c r ≤ (digit w (c*s+r) x : ℚ) / (S:ℚ)^r := by
  unfold read
  split
  · exact le_rfl
  · positivity

theorem paid (h : Room w s x a y) {S : ℕ} (pos : 0 < S) {p : ℚ}
    (price : p ≤ (a:ℚ)/S) (c r : ℕ) :
    Forest.liftMark p (read w s S y c) r + read w s S x (c+1) r ≤
      read w s S (addMark w s x a y) (c+1) r := by
  by_cases le : r ≤ c+1
  · conv_rhs => rw [read,if_pos le,moveDigit h,Nat.cast_add,add_div]
    rw [add_comm]
    apply add_le_add (readLe _ _ _ _ _ _)
    cases r with
    | zero =>
      exact (readLe _ _ _ _ _ _).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity))
    | succ r =>
      rw [Forest.liftMark,if_pos (by omega : 1 ≤ c*s+(r+1)),
        show c*s+(r+1)-1 = c*s+r by omega,Nat.cast_add,Nat.cast_mul,add_div]
      apply add_le_add (readLe _ _ _ _ _ _)
      refine (mul_le_mul price (readLe _ _ _ _ _ _) (readNN _ _ _ _ _ _) (by positivity)).trans ?_
      rw [div_mul_div_comm,pow_succ']
  · cases r with
    | zero => omega
    | succ r =>
      simp only [Forest.liftMark,read,if_neg le,if_neg (by omega : ¬ r+1 ≤ c),
        if_neg (by omega : ¬ r ≤ c),mul_zero,add_zero,le_refl]

#print axioms paid
#print axioms readStep
end SweepWord
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
