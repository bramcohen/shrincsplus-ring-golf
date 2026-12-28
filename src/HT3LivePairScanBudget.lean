import HT3LivePairScanBound
import HT3LivePairScanSeg
import Uniform2752BranchLaunch

/-! Statement and proofs; built by the lead before landing.

The lazy matched scan is a simulation with fuel seven per record plus five, whose step and cycle counts are
exactly the scan price, with no block, ending in the inserted state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {t v : MachineState} {n p : Nat}

theorem Matched.scan_sim {a : _} (table : Matched.Table t n p) (fresh : Matched.Fresh t v a n p)
    (start : v.pc = TopCombine.loc (LeafAll.caller m) 283) (mode : t.getReg .x7 = 0) :
    SimRun m.image v
      (Branch.segIdeal m.image (7*n+5)
        (fun i j b => i = scanSteps v n ∧ j = scanSteps v n ∧ b = 0)
        (fun u => HT3.Matched.Inserted (LeafAll.caller m) t u a n p) v)
      (7*n+5)
      (fun u r c => r = (u,c) ∧ (c.steps = scanSteps v n ∧ c.cycles = scanSteps v n ∧ c.blocks = 0) ∧
        HT3.Matched.Inserted (LeafAll.caller m) t u a n p) :=
  Branch.segIdeal_sim ⟨scanSteps v n, scanSteps_le v n, scanSteps v n, 0, ⟨rfl,rfl,rfl⟩,
    Matched.scan_seg table fresh start mode⟩

#print axioms Matched.scan_sim
end Alias29.U2752.HT3.Launch.Group
