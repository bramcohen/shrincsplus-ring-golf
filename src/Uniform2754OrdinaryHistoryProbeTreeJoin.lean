import Uniform2754OrdinaryHistoryProbeCenterMargin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Seam.Tree
open Finset.Nat
abbrev Wire := Bool × ℕ × ℕ
def glue (x y : Wire) : Wire :=
  (x.1 || y.1,x.2.1 + x.1.toNat,y.2.2 + y.1.toNat)
def overlap (x y : Wire) : ℕ := max x.2.2 y.2.1
abbrev Action := ℕ → (Wire → ℚ) → ℚ

def single (w : Wire) (m : ℕ) (v : ℚ) : Action :=
  fun k f => v * (m.choose k : ℚ) * f w

def join (A B : Action) : Action :=
  fun k f => ∑ ij ∈ antidiagonal k,∑ ab ∈ antidiagonal ij.1,
    A ab.1 (fun x => B ab.2 (fun y => ((overlap x y).choose ij.2 : ℚ) * f (glue x y)))

theorem oneJoin (x y : Wire) (m n : ℕ) (u v : ℚ) :
    join (single x m u) (single y n v) =
      single (glue x y) (m+n+overlap x y) (u*v) := by
  funext k f
  simp only [join,single, Nat.add_choose_eq m n, Nat.add_choose_eq (m+n) (overlap x y),
    Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul]
  apply sum_congr rfl
  intro ij _
  apply sum_congr rfl
  intro ab _
  ring
#print axioms oneJoin
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
