import Uniform2754OrdinaryHistoryNamed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
def rest (j : ℕ) : Occurrence := fun k n a r =>
 deepAt j k n a r ∧ ¬shape j 3 k n a r
theorem deepSplit (j : ℕ) (k : Fin 3) (n : ℕ) :
  occurrenceCost (deepAt j) k n =
  occurrenceCost (shape j 3) k n + occurrenceCost (rest j) k n := by
 unfold occurrenceCost
 rw [←avgPlus]
 apply congrArg avg
 funext a
 rw [←mul_add,←avgPlus]
 apply congrArg (fun y => Load.unitCap k * avg y)
 funext r
 by_cases h : shape j 3 k n a r
 · simp [Masks.ind,rest,h,h.1.1]
 simp [Masks.ind,rest,h]
def firstThree {n : ℕ} (h : 3 ≤ n) : Fin 3 ↪ Fin n :=
 ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩,fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)⟩
def inRange (j : Fin 44) := 1 ≤ j.val ∧ j.val ≤ 27
def ordered (j : Fin 44) : Rates := fun k i =>
 if h : 3 ≤ i.val+1 then
  if inRange j then
   ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,pinCost j.val k (s,firstThree h)
  else 0
 else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
