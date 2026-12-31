import Alias29FieldBlocks
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
theorem validHalf (a w t d : Word) (hw : w ≠ 0#64) (h : t.toNat + d.toNat + 2*w.toNat ≤ 16777216)
  (he : t.toNat%2 = 0) (hd : d.toNat%2 = 0) :
  accessValid ((rv64_remu a w <<< (1 : Nat)) + t + d) 2 = true := by
 unfold accessValid rangeValid
 rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
  BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
 have hs : (rv64_remu a w).toNat < w.toNat := by
  rw [rv64_remu, if_neg (by simpa using hw),BitVec.toNat_umod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h;exact hw (BitVec.eq_of_toNat_eq h)))
 generalize (rv64_remu a w).toNat = n at *
 rw [Nat.mod_eq_of_lt (show n*2^1 < 2^64 by omega),
     Nat.mod_eq_of_lt (show n*2^1+t.toNat < 2^64 by omega),
     Nat.mod_eq_of_lt (show n*2^1+t.toNat+d.toNat < 2^64 by omega)]
 change n*2+t.toNat+d.toNat+2 ≤ 16777216 ∧ (n*2+t.toNat+d.toNat)%2=0
 omega
theorem nextPC (s : MachineState) (off : Word) (i : Nat) (h : s.pc = pc base i) :
  (readHalf s off).pc = pc base (i+1) := by
 change s.pc + 4 = _
 rw [h,pc,pc,BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add];rfl
def st0 (base : Word) (s : MachineState) := readHalf (post base 0 b0.res s) 0
def st1 (base : Word) (s : MachineState) := readHalf (post base 52 b1.res s) 510
def st2 (base : Word) (s : MachineState) := readHalf (post base 68 b2.res s) 0
def st3 (base : Word) (s : MachineState) := readHalf (post base 85 b3.res s) 0
def st4 (base : Word) (s : MachineState) := readHalf (post base 124 b4.res s) 0
def st5 (base : Word) (s : MachineState) := readHalf (post base 144 b5.res s) 0
def st6 (base : Word) (s : MachineState) := readHalf (post base 164 b6.res s) 0
def st7 (base : Word) (s : MachineState) := readHalf (post base 184 b7.res s) 0
def st8 (base : Word) (s : MachineState) := readHalf (post base 204 b8.res s) 0
def st9 (base : Word) (s : MachineState) := readHalf (post base 220 b9.res s) 0
def st10 (base : Word) (s : MachineState) := readHalf (post base 239 b10.res s) 0
def st11 (base : Word) (s : MachineState) := readHalf (post base 255 b11.res s) 0
def st12 (base : Word) (s : MachineState) := (post base 271 b12.res s).setPC (s.getReg .x1 &&& ~~~1#64)
end Alias29.Images.Fields
