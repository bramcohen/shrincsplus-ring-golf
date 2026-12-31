import Alias29FieldDivide
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def loaded (s : MachineState) (a i : Nat) :=
 s.getReg .x7 = (BitVec.ofNat 16 (Alias29.Alphabet.word a i)).zeroExtend 64
theorem addrEq (x b d : Word) :
  ((x <<< (1 : Nat)) + b + d) = BitVec.ofNat 64 (b.toNat+d.toNat+2*x.toNat) := by
 rw [BitVec.add_assoc,BitVec.add_comm,BitVec.ofNat_add,BitVec.ofNat_add,
     BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]
 congr 1
theorem loadedAt {s : MachineState} {d : Word} (t w : Word) (x : Word) {a : Nat}
  (hx : s.getReg .x7 = (rv64_remu x w <<< (1 : Nat)) + t)
  (hw : w ≠ 0#64) (h : Reads (readHalf s d) a w.toNat (t.toNat+d.toNat)) :
  loaded (readHalf s d) a (x.toNat % w.toNat) := by
 unfold loaded
 change ((readHalf s d).getHalfword (s.getReg .x7 + d)).zeroExtend 64 = _
 rw [hx,addrEq,rv64_remu,if_neg (by simpa using hw),BitVec.toNat_umod]
 rw [h _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (fun he => hw (BitVec.eq_of_toNat_eq he))))]
def front (s : MachineState) := rv64_divu (s.getMem 4168 >>> (14 : Nat)) 5265
def wideAt (s : MachineState) (b r : Word) :=
 let x := rv64_remu (s.getMem (b+80) >>> (2 : Nat)) r
 let y := rv64_remu (s.getMem (b+88) >>> (1 : Nat)) r
 let lo := x+y*r
 let hi := rv64_mulhu y r + (if BitVec.ult lo (y*r) then 1 else 0)
 ((hi <<< (16 : Nat)) ||| (lo >>> (48 : Nat)), (lo <<< (16 : Nat)) >>> (16 : Nat))
end Alias29.Images.Fields
