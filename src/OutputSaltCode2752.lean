import OutputStores2752
import Alias29Reloc

/-! §3.2. RV64 instruction encodings for replacing salt bits in place.
All offsets and shift amounts are known when the layout is chosen.
The only source registers are x8 and x9. -/

namespace Alias29.U2752.SaltWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Pack (addr)
set_option autoImplicit false

abbrev Code := List (BitVec 32)

/-- The 12-bit address field is signed. Use x0 below 2048 and x12
(set to 4096 by LUI) for the upper part of the buffer. -/
def baseReg (j : Nat) : Reg := if j < 246 then .x0 else .x12
def disp (j : Nat) := BitVec.ofNat 12 (80 + 8*j)
def load (j : Nat) := disp j ++ (if j < 246 then 0x03283#20 else 0x63283#20)
def store (j : Nat) :=
  (disp j).extractLsb' 5 7 ++ (if j < 246 then 0x503#13 else 0x563#13) ++
    (disp j).extractLsb' 0 5 ++ 0x23#7

private def check (w : BitVec 32) (i : Instr) : Bool :=
  match decodeInstruction w with
  | some (.base op) => decide (op = i)
  | _ => false

private theorem checked {w : BitVec 32} {i : Instr} (h : check w i = true) :
    decodeInstruction w = some (.base i) := by
  unfold check at h
  split at h
  · rename_i op eq
    rw [eq, of_decide_eq_true h]
  · contradiction

set_option maxRecDepth 6400 in
set_option maxHeartbeats 1200000 in
theorem access {j : Nat} (hj : j < 344) (s : MachineState) (ptr : s.getReg .x12 = 4096) :
    decodeInstruction (load j) = some (.base (.LD .x5 (baseReg j) (disp j))) ∧
    decodeInstruction (store j) = some (.base (.SD (baseReg j) .x5 (disp j))) ∧
    s.getReg (baseReg j) + signExtend12 (disp j) = addr 80 j := by
  have all : ∀ i : Fin 344, check (load i) (.LD .x5 (baseReg i) (disp i)) = true ∧
      check (store i) (.SD (baseReg i) .x5 (disp i)) = true ∧
      (if i.val < 246 then 0#64 else 4096#64) + signExtend12 (disp i) = addr 80 i := by
    decide +kernel
  obtain ⟨ld, sd, dst⟩ := all ⟨j,hj⟩
  refine ⟨checked ld, checked sd, ?_⟩
  have reg : s.getReg (baseReg j) = (if j < 246 then 0#64 else 4096#64) := by
    unfold baseReg
    split
    · rfl
    · exact ptr
  rw [reg]
  exact dst

def shift (op : BitVec 20) (k : BitVec 6) := 0#6 ++ k ++ op

theorem shifts (k : BitVec 6) :
    decodeInstruction (shift 0x45313 k) = some (.base (.SRLI .x6 .x8 k)) ∧
    decodeInstruction (shift 0x4d313 k) = some (.base (.SRLI .x6 .x9 k)) ∧
    decodeInstruction (shift 0x49393 k) = some (.base (.SLLI .x7 .x9 k)) ∧
    decodeInstruction (shift 0x2d393 k) = some (.base (.SRLI .x7 .x5 k)) ∧
    decodeInstruction (shift 0x39393 k) = some (.base (.SLLI .x7 .x7 k)) ∧
    decodeInstruction (shift 0x3d393 k) = some (.base (.SRLI .x7 .x7 k)) := by
  have all : ∀ i : BitVec 6, check (shift 0x45313 i) (.SRLI .x6 .x8 i) = true ∧
      check (shift 0x4d313 i) (.SRLI .x6 .x9 i) = true ∧
      check (shift 0x49393 i) (.SLLI .x7 .x9 i) = true ∧
      check (shift 0x2d393 i) (.SRLI .x7 .x5 i) = true ∧
      check (shift 0x39393 i) (.SLLI .x7 .x7 i) = true ∧
      check (shift 0x3d393 i) (.SRLI .x7 .x7 i) = true := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := all k
  exact ⟨checked a, checked b, checked c, checked d, checked e, checked f⟩

#print axioms access
#print axioms shifts
end Alias29.U2752.SaltWriter
