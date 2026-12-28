import HT3LaunchReload2752

/-! Statement and proofs; built by the lead before landing.

After a reload, the step word of frame 64 is two. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem Reload.step64 {m : Mode} {s z u : MachineState} (b : Reload m s z u) :
    word u (addr 64) 24 = 2 := by
  obtain ⟨p,q,_,retry,_,_,advance,_,kept⟩ := b.trace
  have ne : addr 64 + alignToDword (BitVec.ofNat 64 24) ≠ addr 256 + 24 := by decide +kernel
  have mem : u.getMem (addr 64 + alignToDword (BitVec.ofNat 64 24)) =
      p.getMem (addr 64 + alignToDword (BitVec.ofNat 64 24)) :=
    (congrFun kept.mem _).trans (advance.keep _ ne)
  have s64 := retry.step64
  unfold word at s64 ⊢
  rw [mem]
  exact s64

#print axioms Reload.step64
end Alias29.U2752.HT3.Launch.Group
