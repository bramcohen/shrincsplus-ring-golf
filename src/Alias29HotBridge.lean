import Alias29HotIndex
import Alias29HotLayout
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Digest
set_option maxHeartbeats 16000
set_option maxRecDepth 3200

def answer (a : BitVec 256) : Answer := ⟨a.toNat,a.isLt⟩
def xv (a : BitVec 256) : Word := (a.extractLsb' 78 50).zeroExtend 64
def xw (a : BitVec 256) : Word := (a.extractLsb' 130 62).zeroExtend 64
def xz (a : BitVec 256) : Word := (a.extractLsb' 193 63).zeroExtend 64
def xraw (a : BitVec 256) : Word := a.extractLsb' 0 64

theorem xv_nat (a : BitVec 256) : (xv a).toNat = (limbs (answer a)).2.1.val := by
  rw [limbV,xv,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow];rfl
theorem xw_nat (a : BitVec 256) : (xw a).toNat = (limbs (answer a)).2.2.1.val := by
  rw [limbW,xw,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow];rfl
theorem xz_nat (a : BitVec 256) : (xz a).toNat = (limbs (answer a)).2.2.2.val := by
  rw [limbZ,xz,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
  have hb := a.isLt
  rw [Nat.mod_eq_of_lt (show a.toNat/2^193 < 2^63 by omega)]
  rfl
theorem xraw_nat (a : BitVec 256) : (xraw a).toNat = (answer a).val%2^64 := by
  rw [xraw,BitVec.extractLsb'_toNat,Nat.shiftRight_zero];rfl

theorem digestGate (s : MachineState) (hc : Consts s) (a : BitVec 256) :
    picks s a = true ↔ good (limbs (answer a)) ∧
      positioned s (BitVec.ofNat 64 (carry (answer a))) (xv a) (xraw a) = true := by
  have h := gate_iff s hc (xv a) (xw a) (xz a) (xraw a)
  rw [xv_nat,xw_nat,xz_nat] at h
  exact h

theorem csmall (x : Accepted) : carry x.val < 2^64 :=
  lt_trans x.2.2.2.2 (by decide : limit < 2^64)

theorem flat (q v r : Nat) : indexN q v r = flatIndex q v r := rfl
theorem row_flat (q v r : Nat) :
    (Alias29.point (indexN q v r)).2.1 = (Alias29.point (flatIndex q v r)).2.1 :=
  congrArg (fun i => (Alias29.point i).2.1) (flat q v r)

theorem rowId (x : Accepted) :
    (Alias29.point (indexN (carry x.val) (limbs x.val).2.1.val (x.val.val%2^64))).2.1 = (layout x).1.2.2.2.val :=
  (row_flat _ _ _).trans (row_layout x).symm

theorem digestHit (s : MachineState) (hr : Ready s) (hc : Consts s) (ht : Table s)
    (a : BitVec 256) (h : good (limbs (answer a))) :
    positioned s (BitVec.ofNat 64 (carry (answer a))) (xv a) (xraw a) =
      hit s (BitVec.ofNat 64 (layout ⟨answer a,h⟩).1.2.2.2.val) (xraw a)
        (BitVec.ofNat 64 (layout ⟨answer a,h⟩).2.2.2.2.1.val) := by
  let u : Accepted := ⟨answer a,h⟩
  have e : (BitVec.ofNat 64 (carry (answer a))).toNat = carry (answer a) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (csmall u)]
  have row : (Alias29.point (indexN (BitVec.ofNat 64 (carry (answer a))).toNat (xv a).toNat (xraw a).toNat)).2.1 =
      (layout u).1.2.2.2.val := by
    exact (congrArg (fun i => (Alias29.point i).2.1) (congrArg₂ (fun q v => indexN q v (xraw a).toNat) e (xv_nat a))).trans
      ((congrArg (fun r => (Alias29.point (indexN (carry (answer a)) (limbs (answer a)).2.1.val r)).2.1) (xraw_nat a)).trans (rowId u))
  have mark := (congrArg (· % 108098) e).trans (mark_layout u).symm
  refine (positioned_exact s hr hc ht _ _ _).trans ?_
  exact congrArg₂ (fun i j => hit s (BitVec.ofNat 64 i) (xraw a) (BitVec.ofNat 64 j)) row mark
#print axioms digestGate
#print axioms digestHit
end Alias29.Images.Hot
