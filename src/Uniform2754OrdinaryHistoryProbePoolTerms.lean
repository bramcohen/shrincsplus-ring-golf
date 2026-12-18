import Uniform2754OrdinaryHistoryProbePoolResidual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word clears depart exits lose)
theorem hitsMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) :
    avg (fun y => if clears i p x y then 1 else 0) = (lose i p x:ℚ)/2025 := by
  unfold avg lose
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    split <;> simp

theorem weightedMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (depart i p x y:ℚ) + (if clears i p x y then (1:ℚ) else 0)*u) =
      ((exits i p x:ℚ) + (lose i p x:ℚ)*u)/2025 := by
  unfold avg lose exits
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih]
    split <;> push_cast <;> ring

def offRate (i : ℕ) (s : Rim.Glyph) (x : Word) :=
  (8*lose i [s] x + (if s.1 then 0 else 16200):ℚ)/32400
def onRate (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :=
  (16200+2^i*(exits (i+1) p x:ℚ)+2^i*(lose (i+1) p x:ℚ)*u)/32400

theorem averageOff (i : ℕ) (s : Rim.Glyph) (x : Word) :
    avg (fun y => (if s.1 then (0:ℚ) else 1)/2 +
      (1/2)*(if clears i [s] x y then (1:ℚ) else 0)) = offRate i s x := by
  rw [avgLinear,hitsMean,offRate]
  split <;> ring

theorem averageOn (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (1:ℚ)/2 + 2^i/16*((depart (i+1) p x y:ℚ) +
      (if clears (i+1) p x y then (1:ℚ) else 0)*u)) = onRate i p x u := by
  rw [avgLinear,weightedMean,onRate]
  ring

#print axioms averageOn
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
