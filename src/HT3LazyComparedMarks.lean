import HT3LaunchGroupCompare2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

A comparison of one pending left label with a completed right record writes only the step word of
frame j, so for j below 412 it leaves every retained bank word unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {v z : MachineState} {j : Nat} {l r : Word}

theorem Compared.marks (c : Compared m v z j l r) (hj : j < 412) :
    ∀ q, Retained.Bank q → z.getMem q = v.getMem q := by
  have far : ∀ i, i < 412 → (addr i + 24).toNat < 0x830000 := by decide +kernel
  intro q bank
  refine c.keep q ?_
  rintro rfl
  have h1 := far j hj
  have h2 := bank.1
  omega

#print axioms Compared.marks
end Alias29.U2752.HT3.Launch.Group
