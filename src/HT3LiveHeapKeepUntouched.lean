import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

A live heap keeps every untouched word of the frame area at its original value. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {s u : MachineState} {writes : List Word}

theorem LiveHeap.keep_untouched (live : LiveHeap s u writes) (q : Word)
    (safe : untouched writes q) : u.getMem q = s.getMem q := by
  obtain ⟨lo,hi,nm⟩ := safe
  simp only [List.mem_cons,not_or] at nm
  exact live.keep q (by omega) (by omega) nm.2.2

#print axioms LiveHeap.keep_untouched
end Alias29.U2752.HT3.Launch
