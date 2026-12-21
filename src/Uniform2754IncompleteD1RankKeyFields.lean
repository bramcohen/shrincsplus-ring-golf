import Uniform2754IncompleteD1RankProject

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def keyUnion : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | n+1, x, a =>
    if Nat.beq x 0 then a else keyUnion n (x/16) (a ||| (x%16))

def keyLength : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if Nat.beq x 0 then 0 else Nat.succ (keyLength n (x/16))

theorem keyUnionEq (n x a : ℕ) :
    keyUnion n x a = (decodeMasks n x).foldl (· ||| ·) a := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    simp only [keyUnion,decodeMasks,Nat.beq_eq,h,if_false,List.foldl_cons,ih]

theorem keyLengthEq (n x : ℕ) :
    keyLength n x = (decodeMasks n x).length := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    simp only [keyLength,decodeMasks,Nat.beq_eq,h,if_false,List.length_cons,ih]

def signBit (d : ℕ) : ℤ := if (0x6996:ℕ).testBit d then -1 else 1

theorem signBitEq (d : ℕ) (h : d < 16) :
    signBit d = (-1 : ℤ)^((List.range 4).filter (fun i => d.testBit i)).length := by
  interval_cases d <;> decide

#print axioms signBitEq
#print axioms keyLengthEq
#print axioms keyUnionEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
