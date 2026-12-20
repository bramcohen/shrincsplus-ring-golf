import Uniform2754IncompletePrefixDegreeTrail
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
namespace Stem.Layout

theorem degreeAppend (B : Spot → ℚ) (f : ℕ → ℚ) (u v : List Spot) (i : ℕ) :
    degreeTrail B f (u++v) i = degreeTrail B (degreeTrail B f v) u i := by
  induction u generalizing i with
  | nil => rfl
  | cons z u ih => simp only [List.cons_append,degreeTrail,ih]

theorem degreePerm (B : Spot → ℚ) (f : ℕ → ℚ) {u v : List Spot}
    (h : u.Perm v) (i : ℕ) : degreeTrail B f u i = degreeTrail B f v i := by
  induction h generalizing i with
  | nil => rfl
  | cons z h ih => simp only [degreeTrail,ih]
  | swap a b l => simp only [degreeTrail]; ring
  | trans h g ih ig => exact (ih i).trans (ig i)

#print axioms degreeAppend
#print axioms degreePerm
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
