import Uniform2754IncompletePrefixTrace
import Uniform2754IncompletePrefixCoeff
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

def moves (g : ℤ) (h : ℕ) (d l y : ℤ) :=
  (slotsHere g h).filter fun z => y+d < g*size h ∧ l < (arcs g h).left z ∧
    (arcs g h).left z ≤ y+d ∧ y < (arcs g h).right z

def liftMark (x : ℚ) (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | r+1 => f (r+1) + x * f r

def replay (g : ℤ) (h : ℕ) (d : ℤ) (w : Spot → ℚ) :
    ℕ → ℤ → ℤ → Bool → ℕ → ℚ
  | 0, _, y, need, r => if g*size h ≤ y+d ∧ need = false ∧ r = 0 then 1 else 0
  | c+1, l, y, need, r =>
    ∑ z ∈ moves g h d l y, liftMark (w z)
      (replay g h d w c (y+d) ((arcs g h).right z) (need && decide (z.1+1 ≠ h))) r

theorem replayNN (g : ℤ) (h : ℕ) (d : ℤ) {w : Spot → ℚ} (nn : ∀ z, 0 ≤ w z)
    (c : ℕ) (l y : ℤ) (need : Bool) (r : ℕ) : 0 ≤ replay g h d w c l y need r := by
  induction c generalizing l y need r with
  | zero => rw [replay]; split <;> norm_num
  | succ c ih =>
    rw [replay]
    refine sum_nonneg fun z _ => ?_
    cases r with
    | zero => exact ih _ _ _ _
    | succ r => exact add_nonneg (ih _ _ _ _) (mul_nonneg (nn z) (ih _ _ _ _))

#print axioms replayNN
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
