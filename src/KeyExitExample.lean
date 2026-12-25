import KeyExitPaths

/-! Test image for the exit only. Point x12 at the message, so the
first 16 message bytes supply the computed key in this fixture. The
contest loader still supplies the public key and arbitrary signature.
There is no root computation or signature check in this test image. -/

namespace Alias29.U2752.KeyExit.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def image : Image := ⟨0x03000613 :: code, []⟩
def sample (m : Message) : PublicKey := m.extractLsb' 0 128

private theorem entry (s : MachineState) (m : Message) (pk : PublicKey) (sig : Bytes 2752)
    (pc : s.pc = 0x1000) (inputs : readInputs .verify s = (m, pk, sig)) :
    ∃ t, Steps image s 1 1 t ∧ Ready image (sample m) pk t := by
  let t := execInstrBr s (.ADDI .x12 .x0 48)
  have block : CodeAt image s.pc (0x03000613 :: code) := by
    rw [pc]
    exact CodeAt.of_append (pre := []) (post := []) rfl _ (by decide) (by decide)
  have op : fetch image s = some (.base (.ADDI .x12 .x0 48)) := (block.fetch s rfl).trans rfl
  have step : Steps image s 1 1 t := .step op rfl (.refl _)
  have key : Stored s pk := Stored.of_inputs inputs
  have msg := congrArg (fun i : Input size .verify => i.1) inputs
  change readBuffer s 48 32 = m at msg
  have words := (Pack.read_iff s 48 4 m (by decide) (by decide)).mp msg
  refine ⟨t, step, block.tail, key.keep rfl rfl, ?_⟩
  have ptr : t.getReg .x12 = 48 := rfl
  constructor <;> rw [ptr]
  · decide
  · decide
  · rw [lo, sample, BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    exact words 0 (by decide)
  · rw [hi, sample, BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    exact words 1 (by decide)

/-- A fresh verifier run for every input and every hash. -/
theorem run (kg sg : Image) (h : Hash) (m : Message) (pk : PublicKey) (sig : Bytes 2752) :
    evalWithAnswerFn h ((submission kg sg image).run .verify (m, pk, sig)) =
      ⟨if sample m = pk then some () else none, 11, 0⟩ := by
  let sub := submission kg sg image
  let s := initialState sub .verify (m, pk, sig)
  have fits : image.byteSize < MAX_PROGRAM_BYTES := by decide
  have init := loaded (kg := kg) (sg := sg) (vf := image) .verify (m, pk, sig) fits
  obtain ⟨t, setup, ready⟩ := entry s m pk sig init.pc init.inputs
  obtain ⟨u, d⟩ := KeyExit.run ready.here ready.key ready.buf
  have ran := evaluated_prefix_halt (setup.trans d.steps) h (CYCLE_LIMIT - 11) d.halt d.mode
  rw [d.status, show CYCLE_LIMIT - 11 + 1 + (1 + 9) = CYCLE_LIMIT by decide] at ran
  change evalWithAnswerFn h (sub.run .verify (m, pk, sig)) = _
  change evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT
    (initialState sub .verify (m, pk, sig))) = _ at ran
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ran]
  split <;> rfl

/-- Equality, a mismatch in only the low word and a mismatch in only
the high word, all with the same cost. -/
theorem examples (kg sg : Image) (h : Hash) (sig : Bytes 2752) :
    let sub := submission kg sg image
    let check := fun pk => evalWithAnswerFn h (sub.run .verify (0x10000000000000001, pk, sig))
    check 0x10000000000000001 = ⟨some (), 11, 0⟩ ∧
    check 0x10000000000000000 = ⟨none, 11, 0⟩ ∧
    check 1 = ⟨none, 11, 0⟩ := by
  dsimp only
  rw [run, run, run]
  exact ⟨rfl, rfl, rfl⟩

#print axioms run
#print axioms examples
end Alias29.U2752.KeyExit.Example
