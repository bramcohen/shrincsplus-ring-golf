import Uniform2754IncompleteD1PackedInput
import Uniform2754IncompleteD1PackedRoot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit digitAdd shiftDigit)
set_option Elab.async false
set_option exponentiation.threshold 4096

def binIndex (z : ℕ × ℕ) := 4*z.1 + z.2

def packedIndex (p : PackedRow) :=
  let s := p.state
  let h := (s.flags.testBit 3 || s.center != 0).toNat +
    (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat
  binIndex (s.count,min s.count h)

def binMass (w : ℕ) (ys : List PackedRow) := (ys.map (PackedRow.rootMass w)).sum

def binWord (w : ℕ) (ys : List PackedRow) :=
  (ys.map fun p => p.rootMass w <<< (packedIndex p * 384)).sum

def binTotal (w i : ℕ) (ys : List PackedRow) :=
  (ys.map fun p => if packedIndex p = i then p.rootMass w else 0).sum

theorem binTotalLe (w i : ℕ) (ys : List PackedRow) : binTotal w i ys ≤ binMass w ys := by
  induction ys with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [binTotal,binMass,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split <;> omega) ih

theorem shiftedField {a : ℕ} (ha : a < 2^384) (j i : ℕ) :
    digit 384 i (a <<< (j*384)) = if j = i then a else 0 := by
  rw [shiftDigit]
  rcases lt_trichotomy j i with h|h|h
  · rw [if_pos h.le,if_neg h.ne,digit,Nat.div_eq_of_lt,Nat.zero_mod]
    exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · subst i
    rw [if_pos le_rfl,if_pos rfl,Nat.sub_self,digit,Nat.zero_mul,Nat.pow_zero,Nat.div_one,
      Nat.mod_eq_of_lt ha]
  rw [if_neg (by omega),if_neg (by omega)]

theorem binWordEq (w i : ℕ) {ys : List PackedRow} (room : binMass w ys < 2^384) :
    digit 384 i (binWord w ys) = binTotal w i ys := by
  induction ys generalizing i with
  | nil => simp [binWord,binTotal]
  | cons p ps ih =>
    rw [binMass,List.map_cons,List.sum_cons] at room
    change p.rootMass w + binMass w ps < 2^384 at room
    have small : p.rootMass w < 2^384 := by omega
    have rest : binMass w ps < 2^384 := by omega
    rw [binWord,List.map_cons,List.sum_cons,binTotal,List.map_cons,List.sum_cons]
    change digit 384 i ((p.rootMass w <<< (packedIndex p * 384)) + binWord w ps) =
      (if packedIndex p = i then p.rootMass w else 0) + binTotal w i ps
    rw [digitAdd,shiftedField small,ih _ rest]
    intro k
    rw [shiftedField small,ih _ rest]
    have le := binTotalLe w k ps
    split <;> omega

#print axioms binWordEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
