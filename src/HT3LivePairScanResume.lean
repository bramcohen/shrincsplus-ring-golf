import HT3LivePairInsertedSeek
import HT3LivePairScanSeg

/-! Statement and proofs; built by the lead before landing.

From the fresh state of a matched table, the twin scan in lazy mode ends in the inserted state at the seek
pc of the next round. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {t v : MachineState} {n p : Nat}

theorem Matched.scan_resume {a : _} (table : Matched.Table t n p) (fresh : Matched.Fresh t v a n p)
    (start : v.pc = TopCombine.loc (LeafAll.caller m) 283) (mode : t.getReg .x7 = 0) :
    KeygenPath.Seg m.image v (scanSteps v n) (scanSteps v n) 0
      (fun u => HT3.Matched.Inserted (LeafAll.caller m) t u a n p ∧
        u.pc = TopSeek.loc (HT3.Launch.seek m) 18) :=
  (Matched.scan_seg table fresh start mode).mono
    (fun _ out => ⟨out, Matched.inserted_seek out mode⟩)

#print axioms Matched.scan_resume
end Alias29.U2752.HT3.Launch.Group
