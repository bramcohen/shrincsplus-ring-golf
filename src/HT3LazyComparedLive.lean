import HT3LazyComparedPersistent
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

A comparison of one pending left label with a completed right record changes only the step word of the
frame, so the live heap extends by that one word. -/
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

variable {m : Mode} {s v z : MachineState} {j : Nat} {l r : Word} {w : List Word}

theorem Compared.live (c : Compared m v z j l r) (live : LiveHeap s v w)
    (low : addr j + 24 ≠ 0x2008) : LiveHeap s z ((addr j + 24) :: w) := by
  refine ⟨(c.keep _ low.symm).trans live.tree,
    fun i hi => (c.persistent_regs i hi).trans (live.regs i hi),?_⟩
  intro q lo hi nm
  have ne : q ≠ addr j + 24 := fun e => nm (List.mem_cons.mpr (Or.inl e))
  have nw : q ∉ w := fun e => nm (List.mem_cons.mpr (Or.inr e))
  exact (c.keep q ne).trans (live.keep q lo hi nw)

#print axioms Compared.live
end Alias29.U2752.HT3.Launch.Group
