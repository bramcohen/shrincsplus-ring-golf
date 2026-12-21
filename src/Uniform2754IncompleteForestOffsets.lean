import Uniform2754IncompleteForestScan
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


def offsetScan (g : ℤ) (h : ℕ) (d : ℤ) (w : Spot → ℕ) (x : ℕ) :
    ℕ → ℤ → Bool → ℕ → ℕ
  | 0, y, need, _ => if g*size h ≤ y+d ∧ need = false then 1 else 0
  | c+1, y, need, k =>
    ∑ i ∈ range k, ∑ z ∈ slice g h d y (y+d-i),
      offsetScan g h d w x c ((arcs g h).right z) (need && decide (z.1+1 ≠ h))
        ((arcs g h).right z-y).toNat * (1+w z*x)

theorem offsetPacked (g : ℤ) (h : ℕ) (d : ℤ) (w : Spot → ℕ) (x c : ℕ)
    (y : ℤ) (need : Bool) (k : ℕ) :
    packed g h d w x c (y+d-k) y need = offsetScan g h d w x c y need k := by
  induction c generalizing y need k with
  | zero => rfl
  | succ c ih =>
    rw [packed,offsetScan,scanSum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro z hz
    have lt := (mem_filter.mp hz).2.2.2.2
    rw [←ih,Int.toNat_of_nonneg (sub_nonneg.mpr lt.le)]
    rw [show (arcs g h).right z + d - ((arcs g h).right z - y) = y+d by ring]

theorem firstOffset (g : ℤ) (h : ℕ) (d : ℤ) (hd : 0 ≤ d) (w : Spot → ℕ) (x c : ℕ) :
    packed g h d w x c (-1) 0 true = offsetScan g h d w x c 0 true (d.toNat+1) := by
  rw [←offsetPacked,Nat.cast_succ,Int.toNat_of_nonneg hd]
  congr 1
  ring

#print axioms firstOffset
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
