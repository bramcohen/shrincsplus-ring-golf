import VerifyDigestPaths

/-! A test prefix for the largest 92-bit salt. Two ordinary
instructions supply it in place of the signature's salt reader. The
digest starts at 0x1008 and runs on arbitrary fresh verifier inputs. -/

namespace Alias29.U2752.VerifyDigest.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

def salt : Salt := ((2^92 - 1 : ℕ) : Salt)

/-- ADDI x8,x0,-1 then SRLI x9,x8,36. -/
def image : Image := ⟨0xfff00413 :: 0x02445493 :: code, []⟩

private theorem value : salt.val = 2^92 - 1 := by
  rw [salt, ZMod.val_natCast, Nat.mod_eq_of_lt (by decide)]

private theorem registers (z : MachineState) :
    let t := execInstrBr z (.ADDI .x8 .x0 0xfff)
    let s := execInstrBr t (.SRLI .x9 .x8 36)
    SaltRegs s salt := by
  constructor
  · change 0#64 + signExtend12 0xfff = _
    rw [value]
    decide +kernel
  · change (0#64 + signExtend12 0xfff) >>> (36#6).toNat = _
    rw [value]
    decide +kernel

private theorem enter (z : MachineState) (pc : z.pc = 0x1000) :
    ∃ s, Steps image z 2 2 s ∧ CodeAt image s.pc code ∧ s.pc = 0x1008 ∧
      SaltRegs s salt ∧ ∀ p, s.getMem p = z.getMem p := by
  have block : CodeAt image z.pc (0xfff00413 :: 0x02445493 :: code) := by
    rw [pc]
    exact CodeAt.of_append (pre := []) (post := []) rfl _ (by decide) (by decide)
  let t := execInstrBr z (.ADDI .x8 .x0 0xfff)
  let s := execInstrBr t (.SRLI .x9 .x8 36)
  have f : fetch image z = some (.base (.ADDI .x8 .x0 0xfff)) := (block.fetch z rfl).trans rfl
  have g : fetch image t = some (.base (.SRLI .x9 .x8 36)) := (block.tail.fetch t rfl).trans rfl
  have st : Steps image z 2 2 s :=
    .step f (show ordinaryStep z _ = some t from rfl)
      (.step g (show ordinaryStep t _ = some s from rfl) (.refl _))
  refine ⟨s, st, block.tail.tail, ?_, registers z, fun _ => rfl⟩
  · change z.pc + 4 + 4 = _
    rw [pc]
    rfl

/-- Stop the interpreter just after HASH. With more fuel the next
instruction would be at 0x1050. No claim about the suffix is needed. -/
theorem run (kg sg : Image) (input : Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    ∃ u, evalWithAnswerFn h (Riscv.execute image 20 z) = ⟨.unfinished, u, 149, 1⟩ ∧
      u.pc = 0x1050 ∧ readBuffer u 4160 32 = h (msg salt input.1) ∧
      readInputs .verify u = input := by
  have fits : image.byteSize < MAX_PROGRAM_BYTES := by decide
  have init := loaded (kg := kg) (sg := sg) (vf := image) .verify input fits
  obtain ⟨s, move, codeAt, pc, regs, keep⟩ := enter _ init.pc
  have ready := Ready.of_initial kg sg input fits codeAt regs (fun p _ _ => keep p)
  obtain ⟨post, cost⟩ := ready.execute move h
  refine ⟨_, ?_, ?_, post.digest, post.inputs⟩
  · have e := cost 0
    rw [Riscv.execute, evalWithAnswerFn_pure] at e
    exact e
  · rw [post.pc, pc]
    rfl

#print axioms run
end Alias29.U2752.VerifyDigest.Example
