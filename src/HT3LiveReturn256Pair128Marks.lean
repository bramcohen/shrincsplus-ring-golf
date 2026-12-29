import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

The retained bank is unchanged from the start of the return at frame 256 through the pair at frame 128. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Pair128.marks_from256 {m : Mode} {h : Hash} {s t v u w : MachineState}
    (b : Return256 m h s t v u) (c : Pair128 m s u w) :
    ∀ q, Retained.Bank q → w.getMem q = t.getMem q := by
  intro q bank
  exact (c.marks q bank).trans (b.marks q bank)

#print axioms Pair128.marks_from256
end Alias29.U2752.HT3.Launch.Group
