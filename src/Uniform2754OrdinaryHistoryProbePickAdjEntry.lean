import Uniform2754OrdinaryHistoryProbePickAdjDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

abbrev Vectors := List (ℚ × ℚ)

theorem mixCat (A B : Vectors) (f : ℕ → ℚ) (i : ℕ) :
    mix (A ++ B) f i = mix A (mix B f) i := by
  induction A generalizing i with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append,mix,ih]

def entry (d e s R r : ℕ) (cs : List Block) (Y : Vectors) (X : ℕ → Vectors)
    (f : ℕ → ℚ) (h : ℕ) :=
  let D := d + (e-r)
  ((h.choose r * e.descFactorial r * D.factorial * R.descFactorial s : ℕ) : ℚ) *
    aggregate cs (fun a k => if a=D then dot Y.length (coeff Y)
      (mix (X k) f) (h-r) else 0)

theorem adjEntry (A Y : Vectors) (X : ℕ → Vectors) (e s R r : ℕ) (cs : List Block)
    (f : ℕ → ℚ) :
    mix A (bill A.length e s R r cs (fun i k => mix (Y ++ X k) f i)) 0 =
    ∑ h ∈ range (A.length+1),coeff A h * entry A.length e s R r cs Y X f h := by
  rw [mixDot,dot]
  apply sum_congr rfl
  intro h _
  simp only [Nat.zero_add,entry,bill,mixCat,mixDot Y]

#print axioms adjEntry
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
