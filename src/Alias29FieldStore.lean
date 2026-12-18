import Alias29FieldLut
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

abbrev Mem := Word → Word
def nib (x : Word) : Byte := (x &&& 15#64).truncate 8
def merge4 (old x : Word) (k : Nat) (last : Bool) :=
  let a := replaceByte old k (nib x)
  let y := x >>> (4 : Nat)
  let b := replaceByte a (k+1) (nib y)
  let z := y >>> (4 : Nat)
  if last then replaceByte b (k+2) ((z &&& 31#64).truncate 8) else
    replaceByte (replaceByte b (k+2) (nib z)) (k+3) (nib (z >>> (4 : Nat)))
def put (old : Mem) (b : Word) (k : Nat) (last : Bool) (x : Word) : Mem :=
  fun a => if a=b then merge4 (old b) x k last else old a
def write (old : Mem) (pos a i : Nat) :=
  put old (BitVec.ofNat 64 (5120+8*(pos/2))) (4*(pos%2)) (pos==11)
    ((BitVec.ofNat 16 (Alias29.Alphabet.word a i)).zeroExtend 64)
theorem store1 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st1 base s).mem = write s.mem 0 a i := by
  have h : (st1 base s).mem = put s.mem (s.getReg .x5 + 1024) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store2 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st2 base s).mem = write s.mem 1 a i := by
  have h : (st2 base s).mem = put s.mem (s.getReg .x5 + 1024) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store3 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st3 base s).mem = write s.mem 11 a i := by
  have h : (st3 base s).mem = put s.mem (s.getReg .x5 + 1064) 4 true (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store4 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st4 base s).mem = write s.mem 2 a i := by
  have h : (st4 base s).mem = put s.mem (s.getReg .x5 + 1032) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store5 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st5 base s).mem = write s.mem 3 a i := by
  have h : (st5 base s).mem = put s.mem (s.getReg .x5 + 1032) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store6 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st6 base s).mem = write s.mem 4 a i := by
  have h : (st6 base s).mem = put s.mem (s.getReg .x5 + 1040) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store7 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st7 base s).mem = write s.mem 5 a i := by
  have h : (st7 base s).mem = put s.mem (s.getReg .x5 + 1040) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store8 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st8 base s).mem = write s.mem 6 a i := by
  have h : (st8 base s).mem = put s.mem (s.getReg .x5 + 1048) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store9 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st9 base s).mem = write s.mem 7 a i := by
  have h : (st9 base s).mem = put s.mem (s.getReg .x5 + 1048) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store10 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st10 base s).mem = write s.mem 8 a i := by
  have h : (st10 base s).mem = put s.mem (s.getReg .x5 + 1056) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store11 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st11 base s).mem = write s.mem 9 a i := by
  have h : (st11 base s).mem = put s.mem (s.getReg .x5 + 1056) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store12 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st12 base s).mem = write s.mem 10 a i := by
  have h : (st12 base s).mem = put s.mem (s.getReg .x5 + 1064) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
#print axioms store1
#print axioms store3
end Alias29.Images.Fields
