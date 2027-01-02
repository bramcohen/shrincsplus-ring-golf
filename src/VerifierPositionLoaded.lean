import VerifierPositionGate

/-! Keep the input words, the split decoder tables and all 256 HASH
output bits available across the verifier's digest and position code. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Digest (good)

def answer (h : Hash) (input : ShrincsGolf.Input size .verify) :=
  h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1)

structure Frame (z : MachineState) (a : BitVec 256) (t : MachineState) : Prop where
  digest : readBuffer t 4160 32 = a
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat → p ≠ 4384 → p ≠ 4392 →
    t.getMem p = z.getMem p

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

theorem Frame.keep (f : Frame z a s)
    (same : ∀ p : Word, p ≠ 4384 → p ≠ 4392 → t.getMem p = s.getMem p) : Frame z a t :=
  ⟨read f.digest same, fun p hp x y => (same p x y).trans (f.mem p hp x y)⟩

theorem Frame.inputs (f : Frame z a t) (loaded : readInputs .verify z = input) :
    readInputs .verify t = input := by
  apply VerifyDigest.retain loaded
  intro p _ hi
  exact f.mem p (by omega) (by intro h; rw [h] at hi; contradiction)
    (by intro h; rw [h] at hi; contradiction)

theorem Frame.tables (f : Frame z a t) (loaded : RankFront.Loaded z) : RankFront.Loaded t := by
  apply loaded.keep
  intro p lo _
  unfold RankFront.start at lo
  exact f.mem p (by omega) (by intro h; rw [h] at lo; contradiction)
    (by intro h; rw [h] at lo; contradiction)

private theorem front : CodeAt image 4096#64
    (SaltReader.code 0 64 64 28 ++ (VerifyDigest.code ++ DigestGate.block)) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

/-- Strengthen `Verifier.digest` with the memory frame needed by the
remaining code. Use the same salt, HASH and digest-gate step theorems. -/
theorem start (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    ∃ s, DigestGate.Parsed (answer h input) s ∧ s.pc = 4368 ∧ Frame z (answer h input) s ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+68) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel s)).charge 215 1 := by
  obtain ⟨s, run, codeAt⟩ := SaltReader.initial kg sg input valid.1 front
    (by decide) (by decide) (by decide)
  have same := run.mem
  have ready := VerifyDigest.Ready.of_initial kg sg input valid.1 (SaltReader.first codeAt)
    ⟨run.lo, run.hi⟩ (fun p _ _ => by rw [MachineState.getMem, same]; rfl)
  obtain ⟨post, execute⟩ := ready.execute run.steps h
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
  · intro fuel
    have e := execute (fuel + 36)
    rw [steps.execute, evalWithAnswerFn_map, charge_charge] at e
    exact e

/-- At the quotient cutoff the failure arm takes exactly four more
instructions, including the halting ECALL. It preserves all memory. -/
theorem halt (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (bad : ¬good (answer h input)) :
    let z := initialState (submission kg sg image) .verify input
    ∃ t, Frame z (answer h input) t ∧ t.pc = 4380 ∧ t.getReg .x10 = 1 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+72) z) =
        ⟨.failure, t, 219, 1⟩ := by
  obtain ⟨s, out, pc, frame, run⟩ := start kg sg input h
  obtain ⟨t, r⟩ := stop pc out bad
  refine ⟨t, frame.keep (fun p _ _ => r.mem p), r.pc, r.status, ?_⟩
  intro fuel
  rw [show fuel + 72 = fuel + 1 + 3 + 68 from rfl, run,
    evaluated_prefix_halt r.steps h fuel r.halt r.mode, r.status]
  rfl

theorem rejected (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (bad : ¬good (answer h input)) :
    evalWithAnswerFn h ((submission kg sg image).run .verify input) = ⟨none, 219, 1⟩ := by
  obtain ⟨t, _, _, _, run⟩ := halt kg sg input h bad
  have done := run (CYCLE_LIMIT - 72)
  rw [show CYCLE_LIMIT - 72 + 72 = CYCLE_LIMIT by decide] at done
  change evalWithAnswerFn h (Riscv.execute ((submission kg sg image).image .verify) CYCLE_LIMIT
    (initialState (submission kg sg image) .verify input)) = _ at done
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure, done]
  rfl

end Alias29.U2752.Verifier.Locate
