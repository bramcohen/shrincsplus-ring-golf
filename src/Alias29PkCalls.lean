import Alias29PkPack
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
open Dp ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 350000
abbrev ADDR_HBUF := 4096#64
variable {im : Image} {base : Word}
theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
 RegsPreserved clob s (writeHash s a) := fun r _ => by cases r <;> rfl
theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
  (h : ∀ i < ws.length, a ≠ base + BitVec.ofNat 64 (8 * i)) :
  (s.writeWords base ws).getMem a = s.getMem a := by
 induction ws generalizing s base with
 | nil => rfl
 | cons w ws ih =>
   simp only [MachineState.writeWords]
   rw [ih]
   · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
   · intro i hi
     have hne := h (i + 1) (by simp; omega)
     intro heq; apply hne
     rw [heq, BitVec.add_assoc]; congr 1
     apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
     have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega
theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
  (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
  (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
  (writeHash s ans).getMem a = s.getMem a := by
 unfold writeHash; rw [MachineState.getMem_setPC]
 apply getMem_writeWords_ne; intro i hi
 simp only [List.length_cons, List.length_nil] at hi
 rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
 · simpa using h0
 · exact h1
 · exact h2
 · exact h3
theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) :
  (writeHash s ans).getMem (s.getReg .x12) = ans.extractLsb' 0 64 ∧
  (writeHash s ans).getMem (s.getReg .x12 + 8#64) = ans.extractLsb' 64 64 ∧
  (writeHash s ans).getMem (s.getReg .x12 + 16#64) = ans.extractLsb' 128 64 ∧
  (writeHash s ans).getMem (s.getReg .x12 + 24#64) = ans.extractLsb' 192 64 := by
 unfold writeHash
 simp only [MachineState.getMem_setPC, MachineState.writeWords]
 generalize s.getReg .x12 = d
 have hne8  : d ≠ d + 8#64  := by intro h; have := congrArg (· - d) h; simp at this
 have hne16 : d ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
 have hne24 : d ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
 have hne8_16 : d + 8#64 ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
 have hne8_24 : d + 8#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
 have hne16_24 : d + 16#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
 have h8 : (d + 8 : Word) = d + 8#64 := rfl
 have ha1 : d + 8#64 + 8 = d + 16#64 := by rw [BitVec.add_assoc]; rfl
 have ha2 : d + 16#64 + 8 = d + 24#64 := by rw [BitVec.add_assoc]; rfl
 rw [h8, ha1, ha2]
 refine ⟨?_, ?_, ?_, ?_⟩
 · rw [MachineState.getMem_setMem_ne hne24, MachineState.getMem_setMem_ne hne16,
    MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
 · rw [MachineState.getMem_setMem_ne hne8_24, MachineState.getMem_setMem_ne hne8_16,
    MachineState.getMem_setMem_eq]
 · rw [MachineState.getMem_setMem_ne hne16_24, MachineState.getMem_setMem_eq]
 · exact MachineState.getMem_setMem_eq
shrincs_block p0 := symRun ⟨true⟩ (part 0 33) 0x1000#64 60
shrincs_block p34 := symRun ⟨true⟩ (part 34 12) 0x1000#64 60
end Alias29.Images.Pk
