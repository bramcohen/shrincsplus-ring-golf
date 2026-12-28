import KeygenHandoffUntouched
import HT3LiveHeapKeepUntouched

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, every live heap over a list of writes agrees on its untouched words with an
installed frame heap of 823 frames. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.live_installed_heap {sk : SecretKey} {s u : MachineState} {writes : List Word}
    (a : Handoff0 sk s) (live : LiveHeap s u writes) :
    ∃ x y, HT3.Frames.Heap 823 x y ∧ ∀ q, HT3.Launch.untouched writes q → u.getMem q = y.getMem q := by
  obtain ⟨x,y,heap,keep⟩ := a.untouched
  refine ⟨x,y,heap,?_⟩
  intro q safe
  have kept := live.keep_untouched q safe
  obtain ⟨lo,hi,nm⟩ := safe
  simp only [List.mem_cons,not_or] at nm
  exact kept.trans (keep q lo hi nm.1 nm.2.1)

#print axioms Handoff0.live_installed_heap
end Alias29.U2752.KeygenPath
