import VerifierDivideLoop
import ExtractFacts

/-! Exact timing for the two control paths of ExtractRun. The public
intermediate states let us count each executed instruction and reuse
their register and memory facts at the two exits. -/
namespace Alias29.U2752.Verifier.Extract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000
open FirstDivide (step)

variable {s : MachineState}

/-- The descriptor reads are unconditionally executed. -/
structure Accessible (s : MachineState) : Prop where
  start : accessValid (s.getReg .x12 + 8#64) 8 = true
  width : accessValid (s.getReg .x12 + 16#64) 8 = true
  modulus : accessValid (s.getReg .x12 + 24#64) 8 = true

attribute [local simp] q1_eq q2_eq q3_eq q4_eq q5_eq q6_eq q7_eq q8_eq ex_ld
  ex_andi ex_srli ex_slli ex_addi gs_eq gs_ne gs_pc gs_mem sx8 sx16 sx24 sx0
  sx63 sx80 aA aW BitVec.add_assoc MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

/-- Load the descriptor and two words, then test the bit offset. -/
theorem firstTen (code : CodeAt image s.pc extract) (access : Accessible s)
    (lo : accessValid (aA s) 8 = true) (mid : accessValid (aA s + 8#64) 8 = true) :
    Steps image s 10 10 (q10 s) := by
  have r1 : Steps image s 1 1 (q1 s) := by
    refine step code 0 (.LD .x19 .x12 8) (by simp) rfl ?_
    rw [q1_eq]
    exact ld_ok _ _ _ _ _ access.start rfl
  have r2 : Steps image (q1 s) 1 1 (q2 s) := by
    refine step code 1 (.LD .x21 .x12 16) (by simp) rfl ?_
    rw [q2_eq]
    exact ld_ok _ _ _ _ _ access.width (by simp)
  have r3 : Steps image (q2 s) 1 1 (q3 s) := by
    refine step code 2 (.LD .x22 .x12 24) (by simp) rfl ?_
    rw [q3_eq]
    exact ld_ok _ _ _ _ _ access.modulus (by simp)
  have r4 : Steps image (q3 s) 1 1 (q4 s) :=
    step code 3 (.ANDI .x20 .x19 63) (by simp) rfl (by rw [q4_eq]; rfl)
  have r5 : Steps image (q4 s) 1 1 (q5 s) :=
    step code 4 (.SRLI .x19 .x19 6) (by simp) rfl (by rw [q5_eq]; rfl)
  have r6 : Steps image (q5 s) 1 1 (q6 s) :=
    step code 5 (.SLLI .x19 .x19 3) (by simp) rfl (by rw [q6_eq]; rfl)
  have r7 : Steps image (q6 s) 1 1 (q7 s) :=
    step code 6 (.ADDI .x19 .x19 80) (by simp) rfl (by rw [q7_eq]; rfl)
  have r8 : Steps image (q7 s) 1 1 (q8 s) := by
    refine step code 7 (.LD .x23 .x19 0) (by simp) rfl ?_
    rw [q8_eq]
    exact ld_ok _ _ _ _ _ lo (by simp)
  have r9 : Steps image (q8 s) 1 1 (q9 s) := by
    refine step code 8 (.LD .x24 .x19 8) (by simp) rfl ?_
    rw [q9_eq]
    exact ld_ok _ _ _ _ _ mid (by simp)
  have r10 : Steps image (q9 s) 1 1 (q10 s) :=
    step code 9 (.BEQ .x20 .x0 36) (by rw [q9_pc]; simp only [BitVec.add_assoc]; rfl)
      rfl (by rw [q10_eq]; rfl)
  exact ((((r1.trans r2).trans r3).trans r4).trans r5).trans
    ((((r6.trans r7).trans r8).trans r9).trans r10)

/-- The nonaligned path also reads the third word and splices both limbs. -/
theorem lastEight (code : CodeAt image s.pc extract) (nz : oo s ≠ 0#64)
    (hi : accessValid (aA s + 16#64) 8 = true) :
    Steps image (q10 s) 8 8 (q18 s) := by
  have fall := q10_fall s nz
  have r11 : Steps image (q10 s) 1 1 (q11 s) :=
    step code 10 (.SUB .x6 .x0 .x20) fall rfl (by rw [q11_eq]; rfl)
  have r12 : Steps image (q11 s) 1 1 (q12 s) := by
    refine step code 11 (.LD .x7 .x19 16#12) (by rw [q11_pc, fall, BitVec.add_assoc]; rfl) rfl ?_
    rw [q12_eq]
    exact ld_ok _ _ _ _ _ hi (by rw [sx16, q11_x19])
  have r13 : Steps image (q12 s) 1 1 (q13 s) :=
    step code 12 (.SRL .x23 .x23 .x20)
      (by simp only [q12_pc, q11_pc, fall, BitVec.add_assoc]; rfl) rfl (by rw [q13_eq]; rfl)
  have r14 : Steps image (q13 s) 1 1 (q14 s) :=
    step code 13 (.SLL .x8 .x24 .x6)
      (by simp only [q13_pc, q12_pc, q11_pc, fall, BitVec.add_assoc]; rfl) rfl (by rw [q14_eq]; rfl)
  have r15 : Steps image (q14 s) 1 1 (q15 s) :=
    step code 14 (.OR .x23 .x23 .x8)
      (by simp only [q14_pc, q13_pc, q12_pc, q11_pc, fall, BitVec.add_assoc]; rfl)
      rfl (by rw [q15_eq]; rfl)
  have r16 : Steps image (q15 s) 1 1 (q16 s) :=
    step code 15 (.SRL .x24 .x24 .x20)
      (by simp only [q15_pc, q14_pc, q13_pc, q12_pc, q11_pc, fall, BitVec.add_assoc]; rfl)
      rfl (by rw [q16_eq]; rfl)
  have r17 : Steps image (q16 s) 1 1 (q17 s) :=
    step code 16 (.SLL .x7 .x7 .x6)
      (by simp only [q16_pc, q15_pc, q14_pc, q13_pc, q12_pc, q11_pc, fall, BitVec.add_assoc]; rfl)
      rfl (by rw [q17_eq]; rfl)
  have r18 : Steps image (q17 s) 1 1 (q18 s) :=
    step code 17 (.OR .x24 .x24 .x7)
      (by simp only [q17_pc, q16_pc, q15_pc, q14_pc, q13_pc, q12_pc, q11_pc,
        fall, BitVec.add_assoc]; rfl) rfl (by rw [q18_eq]; rfl)
  exact (((r11.trans r12).trans r13).trans r14).trans (((r15.trans r16).trans r17).trans r18)

#print axioms firstTen
#print axioms lastEight
end Alias29.U2752.Verifier.Extract
