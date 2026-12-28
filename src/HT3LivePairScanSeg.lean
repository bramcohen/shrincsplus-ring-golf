import HT3LaunchAppendPair2752
import Uniform2752BranchSeg

/-! Statement and proofs; built by the lead before landing.

From the fresh state of a matched table, the twin scan in lazy mode is a segment of the scan price with no
block that ends in the inserted state for the same answer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {t v : MachineState} {n p : Nat}

theorem Matched.scan_seg {a : _} (table : Matched.Table t n p) (fresh : Matched.Fresh t v a n p)
    (start : v.pc = TopCombine.loc (LeafAll.caller m) 283) (mode : t.getReg .x7 = 0) :
    KeygenPath.Seg m.image v (scanSteps v n) (scanSteps v n) 0
      (fun u => Matched.Inserted (LeafAll.caller m) t u a n p) := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  obtain ⟨u,steps,done⟩ := fresh.layout.lazy_run code.twins start (fresh.mode.trans mode)
  exact KeygenPath.Seg.steps steps (Matched.insert table fresh done)

#print axioms Matched.scan_seg
end Alias29.U2752.HT3.Launch.Group
