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


def slice (g : ℤ) (h : ℕ) (d y a : ℤ) :=
  (slotsHere g h).filter fun z =>
    y+d < g*size h ∧ (arcs g h).left z = a ∧ a ≤ y+d ∧ y < (arcs g h).right z

theorem splitMoves (g : ℤ) (h : ℕ) (d y a : ℤ) :
    moves g h d (a-1) y = moves g h d a y ∪ slice g h d y a := by
  ext z
  simp only [moves,slice,mem_union,mem_filter]
  by_cases eq : (arcs g h).left z = a
  · simp [eq]
  · have e : a-1 < (arcs g h).left z ↔ a < (arcs g h).left z := by omega
    simp [eq,e]

theorem splitSum (g : ℤ) (h : ℕ) (d y a : ℤ) (f : Spot → ℕ) :
    (∑ z ∈ moves g h d (a-1) y, f z) =
      (∑ z ∈ moves g h d a y, f z) + ∑ z ∈ slice g h d y a, f z := by
  rw [splitMoves,sum_union]
  apply disjoint_left.mpr
  intro z hz hy
  have lt := (mem_filter.mp hz).2.2.1
  have eq := (mem_filter.mp hy).2.2.1
  exact lt.ne eq.symm

theorem scanSum (g : ℤ) (h : ℕ) (d y : ℤ) (f : Spot → ℕ) (k : ℕ) :
    (∑ z ∈ moves g h d (y+d-k) y, f z) =
    ∑ i ∈ range k, ∑ z ∈ slice g h d y (y+d-i), f z := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,range_zero,sum_empty]
    apply sum_eq_zero
    intro z hz
    have p := (mem_filter.mp hz).2.2
    exact (not_lt_of_ge p.2.1 p.1).elim
  | succ k ih =>
    rw [Nat.cast_succ,←sub_sub,splitSum,ih,sum_range_succ]

#print axioms scanSum
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
