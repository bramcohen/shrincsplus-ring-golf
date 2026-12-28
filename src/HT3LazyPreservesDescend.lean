import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A preservation record survives a seek descent: the descent keeps all of memory, so the kept words
and the retained marks of the original record are the words of the descended state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {s u v : MachineState} {ws : List Word} {d : Word}

theorem Preserves.descend (p : Preserves s u ws d) (kept : TopSeek.Kept u v) :
    Preserves s v ws d :=
  ⟨fun q lo hi ne => (congrFun kept.mem q).trans (p.keep q lo hi ne),
    fun q bank => (congrFun kept.mem q).trans (p.marks q bank)⟩

#print axioms Preserves.descend
end Alias29.U2752.HT3.Launch.Group
