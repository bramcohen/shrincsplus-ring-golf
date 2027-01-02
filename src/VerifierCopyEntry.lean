import VerifierCopyLimbs

/-! Consume the three pointer initializers after the copy. Hand off
the entire span to the first division at PC 5936. -/
namespace Alias29.U2752.Verifier.CopyHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000

def pointers := li 12 descriptors ++ li 13 0x2000 ++ li 14 (0x2000 + 143*32)

theorem pointers_at : CodeAt image 5912 pointers :=
  CodeAt.sub unpack_at 14 6 (by decide +kernel)

theorem divide_at : CodeAt image 5936 divide :=
  CodeAt.sub unpack_at 20 17 (by decide +kernel)

abbrev prepare.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 0xfe8b40#64), r13 := (.c 0x2000#64), r14 := (.c 0x31e0#64) }, [], []⟩, (.c 0x1730#64), .fuel, 6, 6⟩
theorem prepare : (symRun {} pointers 5912 6) = some prepare.res := by rfl

structure AtDivision (s t : MachineState) : Prop extends Copied s t 204 where
  pc : t.pc = 5936
  first : t.getReg .x31 = addrOf 0x6000 0
  last : t.getReg .x11 = addrOf 0x6000 50
  descriptor : t.getReg .x12 = BitVec.ofNat 64 descriptors
  out : t.getReg .x13 = 0x2000
  limit : t.getReg .x14 = 0x2000 + 143*32
  regs : RegsPreserved ([.x12,.x13,.x14] ++ scratch) s t

variable {s t : MachineState}

theorem AtDivision.next (a : AtDivision s t) :
    CodeAt image t.pc divide ∧ accessValid (t.getReg .x12) 8 = true ∧
      t.getMem (t.getReg .x12) = s.getMem (BitVec.ofNat 64 descriptors) := by
  rw [a.pc, a.descriptor]
  exact ⟨divide_at, by decide, a.frame _ (by decide)⟩

theorem span_valid (j : Nat) (hj : j ≤ 50) :
    accessValid (addrOf 0x6000 j) 4 = true := by
  have eq := addr_toNat 0x6000 j (by omega)
  simp [accessValid, rangeValid, MEMORY_BYTES, eq]
  omega

theorem first_division (pc : s.pc = 5856) :
    ∃ t, Steps image s 1030 1030 t ∧ AtDivision s t := by
  obtain ⟨u, copy, a⟩ := run pc
  have setupSteps := symRun_sound prepare pointers_at u a.pc True.intro
  refine ⟨_, copy.trans setupSteps, ⟨⟨a.high, a.outside, a.frame⟩, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩⟩
  · unfold addrOf; exact a.base
  · unfold addrOf; exact a.top
  · have keep : RegsPreserved [.x12,.x13,.x14] u (prepare.res.toState u) :=
      SymState.regsPreserved rfl _ _
    exact a.regs.trans keep (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_left _ h)

/-- From a preserved loader input, reach the actual first divide with
the signature's high 203 bytes as the dividend. The whole prefix uses
only ordinary instructions, independently of the answer function. -/
theorem execute (input : ShrincsGolf.Input size .verify) (pc : s.pc = 5856)
    (live : readInputs .verify s = input) :
    ∃ t, AtDivision s t ∧ readInputs .verify t = input ∧
      memLimbs t 0x6000 51 = limbsBE (2^32) 51 (input.2.2.toNat / 256^2549) ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+1030) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 1030 0 := by
  obtain ⟨t, steps, a⟩ := first_division pc
  have buf : readBuffer s 80 2752 = input.2.2 := by rw [← live]; rfl
  refine ⟨t, a, a.inputs.trans live, a.limbs buf 51 le_rfl, ?_⟩
  intro h fuel
  rw [steps.execute, evalWithAnswerFn_map]

#print axioms AtDivision.next
#print axioms span_valid
#print axioms first_division
#print axioms execute
end Alias29.U2752.Verifier.CopyHigh
