import SignLogHT3WalkRecords2752
import Top2752ScanUseLay

/-! Statement and proofs; built by the lead before landing.

If every nonroot frame is represented by a list of at most twice its capacity, the lists are aligned, above the scratch floor and inside memory. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem lists_of_nodes {s : MachineState}
    (rep : ∀ j, 2 ≤ j → j < 824 → ∃ (es : List Alias29.U2752.Top.Ent)
      (lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat) (c : Nat),
      Alias29.U2752.Top.Mem.Node s j es lr c ∧
        es.length ≤ 2 * Alias29.U2752.HT3.Frames.capacity j) :
    Lists s := by
  intro j lo hi
  obtain ⟨es, lr, c, node, len⟩ := rep j lo hi
  have h0 : Alias29.U2752.Top.Mem.frameAt j 0 = frame j := by
    simp [Alias29.U2752.Top.Mem.frameAt, frame, Alias29.U2752.HT3.Frames.addr,
      Alias29.U2752.HT3.Frames.w]
  have hs : listStart s j = Alias29.U2752.Top.Mem.startOf s j := by
    simp only [listStart, Alias29.U2752.Top.Mem.startOf, Alias29.U2752.Top.Mem.half, h0]
  have he : listEnd s j = Alias29.U2752.Top.Mem.endOf s j := by
    simp only [listEnd, Alias29.U2752.Top.Mem.endOf, Alias29.U2752.Top.Mem.half, h0]
  have facts := Alias29.U2752.Top.Mem.out_facts j hi
  have wide := Alias29.U2752.Top.Mem.wideL j hi
  have st := node.start
  have fi := node.finish
  unfold MEMORY_BYTES
  rw [hs, he]
  refine ⟨by omega, by omega, by omega⟩

#print axioms lists_of_nodes
end Alias29.U2752.SignerLog.HT3Walk
