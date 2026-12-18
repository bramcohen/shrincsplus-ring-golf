import Alias29FieldRoute
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
set_option maxHeartbeats 60000
set_option Elab.async false
set_option maxRecDepth 2500

def view (m : Mem) (first col slot row tail head count : Word) : Mem := fun a =>
  if a = 4360 then tail else
  if a = 4368 then head else
  if a = 4376 then count else
  if a = 4320 then first ||| (col <<< (9 : Nat)) ||| (slot <<< (19 : Nat)) ||| (row <<< (28 : Nat)) else
  if a = 4352 then row else
  if a = 4344 then slot else
  if a = 4336 then col else
  if a = 4328 then first else m a
def width (c r : Word) := (6#64 - ((if BitVec.ult c 960 then 1 else 0) + (if BitVec.ult r 312 then 1 else 0)))
def headBits (x d : Word) :=
  (x >>> (29 : Nat)) &&& ((18446744073709551615#64 <<< (d.toNat%64)) ^^^ 18446744073709551615#64)

theorem metaView (base : Word) (s : MachineState) : (st0 base s).mem =
    let d := width (s.getReg .x16) (s.getReg .x12)
    view s.mem (s.getMem 4160 &&& 511) (s.getReg .x16) (s.getReg .x13) (s.getReg .x12)
      (routeWord s) (headBits (s.getMem 4160) d) d := rfl

def height (c r : Nat) := if c < 960 then (if r < 312 then 4 else 5) else (if r < 312 then 5 else 6)
theorem depth (c r : Nat) (hc : c < 2^64) (hr : r < 2^64) :
    width (BitVec.ofNat 64 c) (BitVec.ofNat 64 r) = BitVec.ofNat 64 (height c r) := by
  simp only [width,BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hr,
    decide_eq_true_eq,show (960 : Word).toNat = 960 from rfl,show (312 : Word).toNat = 312 from rfl,height]
  split_ifs <;> rfl

theorem headerNat (x : Word) (c r : Nat) :
    (headBits x (BitVec.ofNat 64 (height c r))).toNat =
      x.toNat/2^29 % (2^height c r) := by
  unfold height headBits
  split_ifs <;> rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · exact Nat.and_two_pow_sub_one_eq_mod _ 5
  · exact Nat.and_two_pow_sub_one_eq_mod _ 5
  · exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem firstNat (s : MachineState) (a : BitVec 256) (h : Check.Words s a)
    (g : good (limbs (answer a))) : (s.getMem 4160 &&& 511).toNat = (layout ⟨answer a,g⟩).1.1.val := by
  have e : (s.getMem 4160).toNat = (limbs (answer a)).1.val%2^64 := by
    rw [h.1];exact (xraw_nat a).trans (rawBits_low _).symm
  rw [BitVec.toNat_and,e]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 9).trans (Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 2^64))

theorem headNat (s : MachineState) (a : BitVec 256) (h : Check.Words s a)
    (g : good (limbs (answer a))) (c r : Nat) :
    (headBits (s.getMem 4160) (BitVec.ofNat 64 (height c r))).toNat =
      (route ⟨answer a,g⟩).1.val % 2^height c r := by
  have e : (s.getMem 4160).toNat = (limbs (answer a)).1.val%2^64 := by
    rw [h.1];exact (xraw_nat a).trans (rawBits_low _).symm
  rw [headerNat,e,routeOne,Nat.mod_mod_of_dvd _ (show 2^height c r ∣ 64 by unfold height;split_ifs <;> decide)]
  exact Digest.slice _ _ _ _ (by unfold height;split_ifs <;> decide)
#print axioms metaView
#print axioms headNat
end Alias29.Images.Fields
