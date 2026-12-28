import HT3LivePairFreshSeg
import HT3LivePairScanSeg

/-! Statement and proofs; built by the lead before landing.

From a matched table, the pair hash segment of the caller ends at the twin scan entry in a fresh state for
some answer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {t : MachineState} {n p : Nat}

theorem pair_scan_entry (ready : TopHash.PairReady t)
    (pc : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136) (table : HT3.Matched.Table t n p) :
    KeygenPath.Seg m.image t 43 190 1
      (fun v => ∃ a, v.pc = TopCombine.loc (LeafAll.caller m) 283 ∧ HT3.Matched.Fresh t v a n p) := by
  have code : HT3.Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact HT3.Matched.keygen
    | sign => exact HT3.Matched.signer
  refine (ready.fresh_seg code.hash pc table).mono ?_
  intro v ⟨a,atScan,fresh⟩
  refine ⟨a,?_,fresh⟩
  rw [atScan]
  cases m <;> rfl

#print axioms pair_scan_entry
end Alias29.U2752.HT3.Launch.Group
