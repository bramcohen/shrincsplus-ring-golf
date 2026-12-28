import HT3LaunchInsert2752
import Uniform2752BranchSeg

/-! Statement and proofs; built by the lead before landing.

The fixed-cost prefix of the first matched insertion as a per-branch segment: from the first pair
state the 43 steps, 190 cycles and one block reach the scan of the pair record, with the saved
fields over the answer of the hash, on every branch of the answer function. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open TopCombine (loc)
open TopHash (slot pairWords packet PairReady)
open LeafAll (caller)
open Alias29.U2752.KeygenPath (Seg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {m : Mode} {s t u : MachineState} {p : Nat}

theorem FirstPair.insert_seg (r : FirstPair m s t) (ports : PairReady t)
    (space : Matched.Table t 0 p) :
    Seg m.image t 43 190 1 (fun v => v.pc = loc (caller m) 206 + 308 ∧
      ∃ a, TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p) := by
  have code : Matched.Blocks m.image (caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = loc (caller m) 206 + 136 := by
    rw [r.pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  refine (Seg.of_sim (P := fun v a => v.pc = loc (caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ c q _ => ⟨⟨q.1,q.2.1⟩,?_⟩))).mono ?_
  · rw [q.2.2]; exact ⟨rfl,rfl,rfl⟩
  · rintro v ⟨a,pc,saved⟩
    exact ⟨pc,a,saved⟩

#print axioms FirstPair.insert_seg
end Alias29.U2752.HT3.Launch
