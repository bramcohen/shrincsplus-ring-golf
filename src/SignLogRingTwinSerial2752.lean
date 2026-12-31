import SignLogRingTwinDescend2752

/-! Give explicit index and degree witnesses for selected lanes.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (siblingTag guardTag)

theorem serial (j : ℕ) (x : BitVec 16) (y : BitVec 8) :
    (x.zeroExtend 64 <<< (14:Nat)) + factor j + (y.zeroExtend 64 <<< (8:Nat)) =
      w (initial x.toNat j + 256*y.toNat) := by
  have hx : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  have hy : y.zeroExtend 64 = w y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  rw [hx,hy,factor,w_shl,w_shl,w_add,w_add,initial,show y.toNat*2^8 = 256*y.toNat by omega]

theorem guard_serial (j : ℕ) (x : BitVec 16) (y : BitVec 8) :
    (x.zeroExtend 64 <<< (14:Nat)) + factor j + ((y.zeroExtend 64 + 13#64) <<< (8:Nat)) =
      w (initial x.toNat j + 256*(y.toNat+13)) := by
  have hx : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  have hy : y.zeroExtend 64 = w y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  rw [hx,hy,show 13#64 = w 13 from rfl,factor,w_shl,w_add,w_add,w_shl,w_add,initial,
    show (y.toNat+13)*2^8 = 256*(y.toNat+13) by omega]

structure InRange (d : ℕ) (s : MachineState) : Prop where
  sibling : ∀ j, 2 ≤ j → j ≤ 45 → (extractHalfword (s.getMem (addr j)) 1).toNat < width d j
  digit : ∀ j, 2 ≤ j → j ≤ 45 → (extractByte (s.getMem (addr j)) 6).toNat ≤ degree s j
  owner : (extractHalfword (s.getMem (addr 45)) 0).toNat < width d 45
  guard : (s.getByte 5166).toNat ≤ 22

theorem InRange.path (ok : InRange d s) (lo : 2 ≤ j) (hi : j ≤ 45) {a : Word}
    (lane : Lane (slot j) a) : Selected d j s a :=
  ⟨_,ok.sibling j lo hi,_,ok.digit j lo hi,.inl ⟨(serial j (extractHalfword (s.getMem (addr j)) 1) (extractByte (s.getMem (addr j)) 6)).symm,lane⟩⟩

theorem InRange.last (ok : InRange d s) {a : Word} (lane : Lane 8192 a) :
    Selected d 45 s a := by
  refine ⟨_,ok.owner,(s.getByte 5166).toNat+13,?_,.inr ⟨rfl,(guard_serial 45 (extractHalfword (s.getMem (addr 45)) 0) (s.getByte 5166)).symm,lane⟩⟩
  change (s.getByte 5166).toNat+13 ≤ 35
  have := ok.guard
  omega

#print axioms serial
#print axioms guard_serial
#print axioms InRange.path
#print axioms InRange.last
end Alias29.U2752.Signer.Scan.RingRows.Twin
