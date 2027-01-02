import ReaderPassingCalls2752
import VerifierTyped2752

/-! Message call and parsed state for ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Reader.Program (queryList queryList_bind queryList_pure)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Alias29.Contest (machinePrograms)
namespace Passing
variable {z s t : MachineState} {a : BitVec 256} {input : ShrincsGolf.Input size .verify}

private theorem read (d : readBuffer s 4160 32 = a)
    (keep : ∀ p : Word, p ≠ 4384 → p ≠ 4392 → t.getMem p = s.getMem p) :
    readBuffer t 4160 32 = a := by
  apply (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr
  intro i hi
  have addr : (Pack.addr 4160 i).toNat = 4160 + 8*i := by
    rw [Pack.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [keep]
  · exact (Pack.read_iff s 4160 4 a (by decide) (by decide)).mp d i hi
  all_goals
    have low : (Pack.addr 4160 i).toNat < 4384 := by rw [addr]; omega
    intro e
    rw [e] at low
    contradiction

private theorem front : CodeAt image 4096#64
    (SaltReader.code 0 64 64 28 ++ (VerifyDigest.code ++ DigestGate.block)) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

theorem parsed_calls (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    ∃ s, DigestGate.Parsed (answer h input) s ∧ s.pc = 4368 ∧ Frame z (answer h input) s ∧
      PrefixCalls h image z s [msg (SaltReader.salt input.2.2 0 64 64 28) input.1] := by
  obtain ⟨s, run, codeAt⟩ := SaltReader.initial kg sg input valid.1 front
    (by decide) (by decide) (by decide)
  have same := run.mem
  have ready := VerifyDigest.Ready.of_initial kg sg input valid.1 (SaltReader.first codeAt)
    ⟨run.lo, run.hi⟩ (fun p _ _ => by rw [MachineState.getMem, same]; rfl)
  obtain ⟨post, _⟩ := ready.execute run.steps h
  have hc := CodeAt.sub codeAt VerifyDigest.code.length DigestGate.block.length (by simp)
  rw [List.drop_left, List.take_length] at hc
  change CodeAt image (s.pc + 72) DigestGate.block at hc
  obtain ⟨steps, pc, parsed, _, _, mem⟩ :=
    DigestGate.full (post.pc.symm ▸ hc) post.dst post.digest
  refine ⟨_, parsed, ?_, ⟨read post.digest (fun p _ _ => mem p), ?_⟩, ?_⟩
  · rw [pc, post.pc, run.pc, (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).pc]
    rfl
  · intro p hp _ _
    rw [mem, post.mem p hp, MachineState.getMem, same]
    rfl
  · have q := ready.call.atHash
    have call := hash_calls h q.op q.mode q.valid
    rw [q.input] at call
    exact ((steps_calls h run.steps).trans (steps_calls h ready.call.prep)).trans
      (call.trans (steps_calls h steps))

theorem message_first {h : Hash} {m : Message} (d : Reference.Decoded h m) (pk : PublicKey) :
    ∃ qs, queryList h (machinePrograms images2752 .verify (m,pk,d.encode)) =
      msg d.fields.salt.val m :: qs := by
  let input : ShrincsGolf.Input size .verify := (m,pk,d.encode)
  obtain ⟨t,_,_,_,i,hi⟩ := parsed_calls Keygen.Image2752.image SignerLog.image input h
  refine ⟨queryList h (Riscv.execute image CYCLE_LIMIT t),?_⟩
  change queryList h (machinePrograms images2752 .verify input) = _
  unfold machinePrograms
  rw [map_calls]
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil]
  rw [← calls_stable h _ _ i (images2752_verify_finished h input)]
  change queryList h (Riscv.execute image (CYCLE_LIMIT+i)
    (initialState (submission Keygen.Image2752.image SignerLog.image image) .verify input)) = _
  rw [hi]
  change msg (SaltReader.salt (Wire.pack d.fields) 0 64 64 28) m :: _ = _
  rw [salt_pack_cast]
  rfl

#print axioms parsed_calls
#print axioms message_first
end Passing
end Alias29.U2752.Verifier.Locate
