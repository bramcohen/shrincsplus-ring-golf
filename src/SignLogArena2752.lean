import SignLowerRange

/-! Buffer bounds for the lower trees of the exact-log signer.
The arena starts at 0xc0000. Each slot uses two 32-byte records and
two 4-byte indices. The first mark buffer starts at 0x800000. -/

namespace Alias29.U2752.SignerLog.Arena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (choose count w)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1900000

/-- Only HT0 nodes 2 through 7 have enlarged capacities. -/
def schedule (l : Layer) (j : Nat) : Nat × Nat :=
  match l with
  | .ht0 =>
    if j < 2 then (124,0) else if j < 4 then (512,11800) else if j < 8 then (512,2540)
    else LowerFrames.schedule .ht0 j
  | .ht1 => LowerFrames.schedule .ht1 j
  | .ht2 => LowerFrames.schedule .ht2 j

def cap (l : Layer) (j : Nat) := (schedule l j).2

variable {l : Layer} {j i : Nat}

theorem unchanged (same : l ≠ .ht0 ∨ j < 2 ∨ 8 ≤ j) :
    schedule l j = LowerFrames.schedule l j := by
  cases l with
  | ht2 | ht1 => rfl
  | ht0 =>
    rcases same with h | lo | hi
    · contradiction
    · simp [schedule,LowerFrames.schedule,lo]
    · simp [schedule,show ¬j < 2 by omega,show ¬j < 4 by omega,show ¬j < 8 by omega]

theorem modulus (l : Layer) (j : Nat) : (schedule l j).1 = LowerFrames.modulus l j := by
  cases l with
  | ht2 | ht1 => rfl
  | ht0 =>
    unfold schedule LowerFrames.modulus
    simp only [LowerFrames.schedule]
    split_ifs <;> rfl

theorem positive (lo : 2 ≤ j) (hi : j < count l) : 0 < cap l j := by
  cases l with
  | ht1 | ht2 => exact LowerFrames.cap_pos lo hi
  | ht0 =>
    rcases Nat.lt_or_ge j 8 with small | big
    · simp only [cap,schedule,if_neg (Nat.not_lt.mpr lo),if_pos small]
      split <;> decide
    · unfold cap
      rw [unchanged (.inr (.inr big))]
      exact LowerFrames.cap_pos lo hi

/-- Cumulative slot count before row j. The root has no output list. -/
def slots (l : Layer) : Nat → Nat
  | 0 => 0
  | j+1 => slots l j + cap l j

def cursor (l : Layer) (j : Nat) := 0xc0000 + 72 * slots l j

theorem totals (l : Layer) :
    (slots l (count l), cursor l (count l)) =
      choose l (98224,0x77e980) (101520,0x7b8880) (101064,0x7b0840) := by
  cases l <;> decide +kernel

theorem cursor_step (l : Layer) (j : Nat) :
    cursor l (j+1) = cursor l j + 72 * cap l j := by
  simp only [cursor,slots,Nat.mul_add,Nat.add_assoc]

theorem mono (l : Layer) : Monotone (cursor l) :=
  monotone_nat_of_le_succ (fun j => by rw [cursor_step]; omega)

theorem span (hi : j ≤ count l) :
    0xc0000 ≤ cursor l j ∧ cursor l j < 0x800000 ∧ cursor l j % 8 = 0 := by
  have endAt := congrArg Prod.snd (totals l)
  have mark : cursor l (count l) < 0x800000 := by
    change cursor l (count l) = _ at endAt
    rw [endAt]
    cases l <;> decide
  exact ⟨by unfold cursor; omega,lt_of_le_of_lt (mono l hi) mark,by unfold cursor; omega⟩

/-- Distinct nonempty rows use disjoint half-open intervals. -/
theorem apart (lt : i < j) : cursor l i + 72 * cap l i ≤ cursor l j := by
  rw [← cursor_step]
  exact mono l lt

/-- The four pointer calculations of the frame installer, in machine words. -/
def limit (l : Layer) (j : Nat) := w (cursor l j) + (w (cap l j) <<< (5 : Nat))
def output (l : Layer) (j : Nat) := limit l j + (w (cap l j) <<< (5 : Nat))
def stop (l : Layer) (j : Nat) := output l j + (w (cap l j) <<< (2 : Nat))
def advance (l : Layer) (j : Nat) := stop l j + (w (cap l j) <<< (2 : Nat))

theorem addresses (hi : j < count l) :
    (limit l j).toNat = cursor l j + 32 * cap l j ∧
    (output l j).toNat = cursor l j + 64 * cap l j ∧
    (stop l j).toNat = cursor l j + 68 * cap l j ∧
    (advance l j).toNat = cursor l (j+1) := by
  have bound := (span (show j+1 ≤ count l from hi)).2.1
  rw [cursor_step] at bound ⊢
  simp only [advance,stop,output,limit,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,w,BitVec.toNat_ofNat]
  omega

theorem room (lo : 2 ≤ j) (hi : j < count l) :
    (((w (cursor l j)).truncate 32).zeroExtend 64).ult
      (((limit l j).truncate 32).zeroExtend 64) = true := by
  have pos := positive lo hi
  have bound := (span (show j+1 ≤ count l from hi)).2.1
  rw [cursor_step] at bound
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.zeroExtend,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,(addresses hi).1,w,BitVec.toNat_ofNat]
  omega

#print axioms totals
#print axioms span
#print axioms apart
#print axioms addresses
#print axioms room
end Alias29.U2752.SignerLog.Arena
