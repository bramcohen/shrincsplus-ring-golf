import Uniform2754IncompleteD1PackedRoot
import Uniform2754IncompleteD1PackedDate
import Uniform2754IncompleteD1JumpRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
set_option Elab.async false

def seedMass (r : Row) (c i : ℕ) :=
  mass r.lanes (jumpFields jumpTable r c) i

def seedEntry (r : Row) (c i : ℕ) : List PackedRow :=
  let x := seedMass r c i
  if x = 0 then [] else [⟨jumpOut r c i,0,x⟩]

def seedRows (r : Row) :=
  (List.range (r.lanes+1)).flatMap fun c =>
    (List.range (r.lanes+1)).flatMap (seedEntry r c)

theorem seedEntryEq (r : Row) (c i w : ℕ) (f : State → ℚ)
    (fit : seedMass r c i < 2^w) :
    ((seedEntry r c i).map (PackedRow.value 0 w f)).sum =
      (seedMass r c i : ℚ) * f (jumpOut r c i) := by
  dsimp only [seedEntry]
  split
  next h => simp [h]
  rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,PackedRow.rootEq]
  simp only [PackedRow.rootMass,if_true,digit,zero_mul,pow_zero,Nat.div_one,Nat.mod_eq_of_lt fit]
  rfl

theorem seedEq (r : Row) (w : ℕ) (f : State → ℚ)
    (fit : ∀ c ≤ r.lanes, ∀ i ≤ r.lanes, seedMass r c i < 2^w) :
    jumpMatrix r f = dateValue 0 w f (seedRows r) / r.lanes.factorial := by
  rw [jumpMatrix,matrixEval,dateValue,seedRows,flatRangeSum]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [flatRangeSum]
  apply sum_congr rfl
  intro i hi
  exact (seedEntryEq r c i w f (fit c (Nat.le_of_lt_succ (mem_range.mp hc)) i
    (Nat.le_of_lt_succ (mem_range.mp hi)))).symm

#print axioms seedEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
