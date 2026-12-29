import SignLowerDescent

/-! A first draw at any lower tip. HT1 has 32 short tips, numbered
after the 960 deep ones. The installed triple pointer and header
use the same leaf number in both cases. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {l : Layer} {j i : Nat}

/-- Deep tips start at cut. Only HT1 also uses tips below cut. -/
def leafIndex (l : Layer) (j : Nat) :=
  if j < cut l then j - (cut l - count l / 2) else j - cut l

theorem leafIndex_lt (lo : count l / 2 ≤ j) (hi : j < count l) :
    leafIndex l j < count l / 2 := by
  by_cases h : j < cut l
  · rw [leafIndex,if_pos h]
    cases l <;> simp only [count,cut,choose] at * <;> omega
  · rw [leafIndex,if_neg h]
    cases l <;> simp only [count,cut,choose] at * <;> omega

private theorem deep_origin (lo : cut l ≤ j) (hi : j < count l) :
    origin l j = w (cut l) := by
  induction j, lo using Nat.le_induction with
  | base => cases l <;> decide +kernel
  | succ j lo ih =>
    have prev := ih (by omega)
    have late : w (j+1) ≠ w (cut l) <<< (1 : Nat) := by
      intro eq
      have n := congrArg BitVec.toNat eq
      cases l <;> simp only [w,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
        count,choose,cut] at hi n <;> omega
    unfold origin at prev ⊢
    rw [position]
    rw [prev,if_neg late]
    exact prev

theorem leaf_index (lo : count l / 2 ≤ j) (hi : j < count l) :
    leaf l j (origin l j) = w (leafIndex l j) := by
  by_cases h : j < cut l
  · rw [leaf,leafIndex,if_pos h,if_pos h]
    cases l <;> simp only [count,choose,cut] at lo hi h
    · omega
    · change w j + (-32#64) = w (j-32)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,show (-32#64).toNat = 2^64-32 from rfl,
        bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    · omega
  · rw [leaf,leafIndex,if_neg h,if_neg h,deep_origin (by omega) hi]
    have := count_le l
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega

def tipTag (l : Layer) (i : Nat) := (w i <<< (16 : Nat)) ||| choose l 0x100 0x1100 0x2100

#print axioms leafIndex_lt
#print axioms leaf_index
end Alias29.U2752.LowerFrames
