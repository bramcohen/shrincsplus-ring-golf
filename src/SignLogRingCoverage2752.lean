import SignLogRingTwinDescend2752
import SignRingToMenu
import SignLogRingPosition2752
import SignLogRingPacked2752
import SignLogRingLimit2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Stores.RingMeta (Ordinary item position_bound sibling_bound sibling read_pair read_digits digitAt)
open Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits (limit)
open Uniform2754.Calls (cap)

def Legal (d : ℕ) (s : MachineState) : Prop :=
  (s.getMem 4368).toNat < 2^d ∧ ∀ i, i < 47 → (s.getByte (digitAt i)).toNat ≤ limit i

theorem truncate16 {x : Word} (hx : x.toNat < 2049) :
    (x.truncate 16).toNat = x.toNat := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem coverage (ok : Legal d s) (hd : d ≤ 6) (caps : Caps s) (r : Ordinary s t) :
    InRange d t := by
  constructor
  · intro j _ hi
    obtain ⟨a,b⟩ := sibling_bound ok.1 hd j
    change (extractHalfword (t.getMem (Stores.RingMeta.slot j)) 1).toNat < _
    rw [r.saved j (by omega),item,(read_pair _ _ _ _ _ _).2]
    unfold sibling at a b
    rw [truncate16 b]
    exact lt_min a b
  · intro j _ hi
    have lim := ok.2 j (by omega)
    rw [limit,if_neg (by omega)] at lim
    unfold degree
    change (extractByte (t.getMem (Stores.RingMeta.slot j)) 6).toNat ≤
      if j = 45 then 35 else (extractByte (t.getMem (Stores.RingMeta.slot j)) 5).toNat
    rw [r.saved j (by omega),item,(read_digits _ _ _ _ _ _).2,(read_digits _ _ _ _ _ _).1]
    split
    next last => subst j;exact lim
    next less =>
      have small : cap j < 2^8 := by unfold cap; split_ifs <;> decide
      rw [caps j (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      exact lim
  · obtain ⟨a,b⟩ := position_bound ok.1 hd (45+1)
    change (extractHalfword (t.getMem (Stores.RingMeta.slot 45)) 0).toNat < _
    rw [r.saved 45 (by decide),item,(read_pair _ _ _ _ _ _).1,truncate16 b]
    rw [← Nat.add_assoc] at a
    exact lt_min a b
  · change (extractByte (t.getMem 5160) 6).toNat ≤ 22
    rw [r.outside 5160 (by decide) (by decide) (.inl (by decide))]
    exact ok.2 46 (by decide)
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
