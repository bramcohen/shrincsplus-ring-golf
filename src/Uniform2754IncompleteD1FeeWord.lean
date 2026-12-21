import Uniform2754IncompleteD1Lane
import Uniform2754IncompletePrefixRateCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open _root_.Uniform2754.SideEval.Wide (digit appendDigit)
open Layout

def feeWord (w r : ℕ) := 1 + r * 2^w

structure Encodes (w n x : ℕ) (f : FeeVector) : Prop where
  size : ∀ i, digit w i x ≤ 9^n
  value : ∀ i, f i = (i.factorial : ℚ) * digit w i x

variable {w n x : ℕ} {f : FeeVector}

theorem feeStart (room : 1 < 2^w) : Encodes w 0 1 emptyFees := by
  have e (i : ℕ) : digit w i 1 = if i = 0 then 1 else 0 := by
    cases i with
    | zero => simpa only [_root_.Uniform2754.SideEval.Wide.digit,zero_mul,pow_zero,Nat.div_one,if_true] using Nat.mod_eq_of_lt room
    | succ i =>
      rw [_root_.Uniform2754.SideEval.Wide.digitNext,Nat.div_eq_of_lt room]
      simp
  constructor
  · intro i
    rw [e,pow_zero]
    split <;> omega
  intro i
  cases i <;> simp [emptyFees,e]

theorem Encodes.step (h : Encodes w n x f) {r : ℕ} (lr : r ≤ 8)
    (room : 9^(n+1) < 2^w) : Encodes w (n+1) (x * feeWord w r) (pushFee r f) := by
  have lim : 9^n + r*9^n ≤ 9^(n+1) := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (9^n) lr]
  have eq (i : ℕ) : digit w i (x * feeWord w r) =
      digit w i x + r * (if 1 ≤ i then digit w (i-1) x else 0) := by
    rw [show x * feeWord w r = _root_.Uniform2754.SideEval.Wide.appendLane w r x by
      unfold feeWord _root_.Uniform2754.SideEval.Wide.appendLane
      rw [Nat.shiftLeft_eq,one_mul]
      ring]
    exact appendDigit h.size (lim.trans_lt room) i
  constructor
  · intro i
    rw [eq]
    apply le_trans _ lim
    apply Nat.add_le_add (h.size i)
    apply Nat.mul_le_mul_left
    split
    · exact h.size _
    omega
  intro i
  rw [eq]
  cases i with
  | zero => simp [pushFee,h.value]
  | succ i =>
    simp only [pushFee,h.value,Nat.succ_sub_one,Nat.factorial_succ]
    push_cast
    ring

theorem Encodes.repeatFee (h : Encodes w n x f) {r : ℕ} (lr : r ≤ 8)
    (k : ℕ) (room : 9^(n+k) < 2^w) :
    Encodes w (n+k) (x * feeWord w r ^ k) ((pushFee r)^[k] f) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [←Nat.add_assoc,pow_succ,←mul_assoc,Function.iterate_succ_apply']
    exact (ih ((Nat.pow_le_pow_right (by decide : 0 < 9) (by omega : n+k ≤ n+k.succ)).trans_lt
      room)).step lr room

#print axioms Encodes.repeatFee
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
