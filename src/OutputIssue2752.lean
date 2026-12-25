import OutputStores2752
import IssuedSignatures

/-! Connect an output routine to the successful signing branch of §3.2.
The store premise is the conclusion of `Copy.run`. Any other routine
returning to the same three instructions may also supply it. -/

namespace Alias29.U2752.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Issued

/-- Set t0 to HALT and a0 to zero, then ECALL. -/
def haltCode : List (BitVec 32) := [0x00100293, 0x00000513, 0x00000073]

variable {sg : Image} {s : MachineState} {pc : Word} {k c : Nat}

/-- The two setup instructions preserve the result. The final ECALL is
fetched in the resulting state and costs one more cycle when executed. -/
theorem haltAfter {sig : Signature} (block : CodeAt sg pc haltCode)
    (stores : ∃ u, Steps sg s k c u ∧ u.pc = pc ∧ readOutput size layout .sign u = sig) :
    ∃ t, Steps sg s (k+2) (c+2) t ∧ Halt sg t ∧ readOutput size layout .sign t = sig := by
  obtain ⟨u, steps, here, output⟩ := stores
  unfold haltCode at block
  let v := execInstrBr u (.ADDI .x5 .x0 1)
  let t := execInstrBr v (.ADDI .x10 .x0 0)
  have pv : v.pc = pc+4 := by change u.pc + 4 = _; rw [here]
  have pt : t.pc = pc+4+4 := by change v.pc + 4 = _; rw [pv]
  have fv : fetch sg u = some (.base (.ADDI .x5 .x0 1)) := by rw [block.fetch _ here]; rfl
  have ft : fetch sg v = some (.base (.ADDI .x10 .x0 0)) := by rw [block.tail.fetch _ pv]; rfl
  have halt : fetch sg t = some (.base .ECALL) := by rw [block.tail.tail.fetch _ pt]; rfl
  have finish : Steps sg u 2 2 t :=
    .step fv (show ordinaryStep u _ = some v from rfl)
      (.step ft (show ordinaryStep v _ = some t from rfl) (.refl _))
  exact ⟨t, steps.trans finish, ⟨halt, rfl, rfl⟩, output⟩

/-- A valid stamped body plus its output routine suffices for the
issue branch. This path does not take a failure exit. -/
theorem issue {Salt Body : Type} {kg vf : Image} (h : Hash)
    (w : Wire 2752 Salt Body) {valid : Body → BitVec 256 → Prop}
    {salt : Salt} {b : Body} {digest : BitVec 256}
    (ok : valid (w.stamp salt b) digest) (block : CodeAt sg pc haltCode)
    (stores : ∃ u, Steps sg s k c u ∧ u.pc = pc ∧
      readOutput size layout .sign u = w.pack (w.stamp salt b)) :
    Path h sg True (Issue (submission kg sg vf) w valid salt digest) s := by
  obtain ⟨_, steps, halt, output⟩ := haltAfter block stores
  exact .steps steps (.next ⟨halt, b, ok, output⟩)

#print axioms haltAfter
#print axioms issue
end Alias29.U2752.Pack
