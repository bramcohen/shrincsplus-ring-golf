import OutputCopy2752
import OutputIssue2752
import InputLayout2752
import EvaluatedPrefixHalt

/-! A test image for the output path only. The payload is supplied in the
image data, so this checks loading, the actual copy loop, return, HALT and
readback for every 2,752-byte buffer. It does no signature computation. -/

namespace Alias29.U2752.Pack.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- Set a0 to sp, a1 to 80 and a2 to 344. Call the copy routine. -/
def setup : List (BitVec 32) :=
  [0x00010513, 0x05000593, 0x15800613, 0x010000ef]

def image (sig : Signature) : Image := ⟨setup ++ haltCode ++ Copy.code, bytes sig⟩

theorem byteSize (sig : Signature) : (image sig).byteSize = 2808 := by
  simp only [Image.byteSize, image, bytes, List.length_map, List.length_range]
  rfl

theorem block (sig : Signature) : CodeAt (image sig) 0x101c Copy.code := by
  exact CodeAt.of_append (pre := setup ++ haltCode) (post := []) (by rw [List.append_nil]; rfl)
    _ (by decide) (by decide)

theorem trailer (sig : Signature) : CodeAt (image sig) 0x1010 haltCode := by
  exact CodeAt.of_append (pre := setup) (post := Copy.code)
    rfl _ (by decide) (by decide)

private theorem path (sig : Signature) (s : MachineState)
    (pc : s.pc = 0x1000) (sp : s.getReg .x2 = 16774464)
    (data : readBuffer s 16774464 2752 = sig) :
    ∃ t, Steps (image sig) s 2071 2071 t ∧
      Issued.Halt (image sig) t ∧ readOutput size layout .sign t = sig := by
  let a := execInstrBr s (.ADDI .x10 .x2 0)
  let b := execInstrBr a (.ADDI .x11 .x0 80)
  let c := execInstrBr b (.ADDI .x12 .x0 344)
  let d := execInstrBr c (.JAL .x1 16)
  have pa : a.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have pb : b.pc = 0x1008 := by change a.pc + 4 = _; rw [pa]; rfl
  have pc' : c.pc = 0x100c := by change b.pc + 4 = _; rw [pb]; rfl
  have pd : d.pc = 0x101c := by change c.pc + 16 = _; rw [pc']; rfl
  have ra : d.getReg .x1 = 0x1010 := by change c.pc + 4 = _; rw [pc']; rfl
  have fa : fetch (image sig) s = some (.base (.ADDI .x10 .x2 0)) := by rw [fetch, pc]; rfl
  have fb : fetch (image sig) a = some (.base (.ADDI .x11 .x0 80)) := by rw [fetch, pa]; rfl
  have fc : fetch (image sig) b = some (.base (.ADDI .x12 .x0 344)) := by rw [fetch, pb]; rfl
  have fd : fetch (image sig) c = some (.base (.JAL .x1 16)) := by rw [fetch, pc']; rfl
  have call : Steps (image sig) s 4 4 d :=
    .step fa (show ordinaryStep s _ = some a from rfl)
      (.step fb (show ordinaryStep a _ = some b from rfl)
      (.step fc (show ordinaryStep b _ = some c from rfl)
      (.step fd (show ordinaryStep c _ = some d from rfl) (.refl _))))
  have src : d.getReg .x10 = 16774464 := by
    change s.getReg .x2 + 0 = _
    rw [sp, add_zero]
  have last : CodeAt (image sig) (d.getReg .x1 &&& ~~~1#64) haltCode := by
    rw [ra]
    exact trailer sig
  have copied := Copy.run (block sig) 16774464 sig (by decide) (by decide) (by decide)
    pd src rfl rfl data
  obtain ⟨t, steps, halt, output⟩ := haltAfter last copied
  exact ⟨t, call.trans steps, halt, output⟩

/-- End-to-end execution for an arbitrary test payload. Only the sign
image is relevant. The result is independent of the input and oracle. -/
theorem run (kg vf : Image) (sig : Signature) (sk : SecretKey) (msg : Message) (h : Hash) :
    evalWithAnswerFn h ((submission kg (image sig) vf).run .sign (sk,msg)) =
      ⟨some sig, 2072, 0⟩ := by
  let sub := submission kg (image sig) vf
  let s := initialState sub .sign (sk,msg)
  have fits : (image sig).byteSize < MAX_PROGRAM_BYTES := by rw [byteSize]; decide
  have init := loaded (kg := kg) (sg := image sig) (vf := vf) .sign (sk,msg) fits
  have payload : (sub.image .sign).data = bytes sig := by
    simp only [sub, submission, image]
  have base : dataBase (sub.image .sign) = 16774464 := by
    rw [dataBase, payload]
    simp only [bytes, List.length_map, List.length_range]
    rfl
  have sp : s.getReg .x2 = 16774464 := by
    rw [show s.getReg .x2 = BitVec.ofNat 64 (dataBase (sub.image .sign)) from init.sp, base]
    rfl
  have data : readBuffer s 16774464 2752 = sig := by
    apply readBuffer_eq_of_bytes
    intro j hj
    have len : j < (sub.image .sign).data.length := by
      rw [payload]
      simpa only [bytes, List.length_map, List.length_range] using hj
    rw [← base, show s.getByte _ = _ from init.data j len]
    simp only [submission, image, bytes, List.getElem_map, List.getElem_range]
  obtain ⟨t, steps, halt, out⟩ := path sig s init.pc sp data
  have ran := evaluated_prefix_halt steps h (CYCLE_LIMIT - 2072) halt.op halt.mode
  rw [if_pos (show t.getReg .x10 = 0 from halt.code),
    show CYCLE_LIMIT - 2072 + 1 + 2071 = CYCLE_LIMIT by decide] at ran
  change evalWithAnswerFn h (sub.run .sign (sk,msg)) = _
  change evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT
    (initialState sub .sign (sk,msg))) = _ at ran
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ran]
  change (⟨some (readOutput size layout .sign t), 2072, 0⟩ : RunResult (Bytes 2752)) = _
  rw [out]
  rfl

#print axioms byteSize
#print axioms block
#print axioms trailer
#print axioms run
end Alias29.U2752.Pack.Example
