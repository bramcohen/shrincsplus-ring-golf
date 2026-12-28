import KeygenFirstInsertSeg

/-! Statement and proofs; built by the lead before landing.

The tail of the first matched insertion from the scan state over a fixed answer: the twin scan of at
most eight steps reaches the caller, with the inserted record over the answer. The step count depends
on the answer, so the segment is stated per scan state. -/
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

variable {m : Mode} {s t v u : MachineState} {p : Nat} {a : BitVec 256}

theorem FirstPair.insert_tail (r : FirstPair m s t) (space : Matched.Table t 0 p)
    (fresh : Matched.Fresh t v a 0 p) (pc : v.pc = loc (caller m) 283) :
    ∃ k, k ≤ 8 ∧ Seg m.image v k k 0 (fun u => u.pc = loc (caller m) 159 ∧
      Matched.Inserted (caller m) t u a 0 p) := by
  have code : Matched.Blocks m.image (caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  obtain ⟨u,k,steps,le,done⟩ := fresh.layout.run code.twins pc
  have out := Matched.insert space fresh done
  refine ⟨k,le,Seg.steps steps ⟨?_,out⟩⟩
  rw [out.pc,r.mode,Matched.destination,if_pos rfl]

#print axioms FirstPair.insert_tail
end Alias29.U2752.HT3.Launch
