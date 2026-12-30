import HT3LazyReloadStep64
import HT3LaunchRefilled2752

/-! Statement and proofs; built by the lead before landing.

After a refill, the step word of frame 64 is still two. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem Refilled.step64 {m : Mode} {h : Hash} {s z y : MachineState} {k : Nat}
    (a : Refilled m h s z y k) : word y (addr 64) 24 = 2 := by
  obtain ⟨u,v,_,back,_,_,_,_,out⟩ := a.trace
  have mem : y.getMem (addr 64 + alignToDword (BitVec.ofNat 64 24)) =
      u.getMem (addr 64 + alignToDword (BitVec.ofNat 64 24)) :=
    out.preserved.keep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s64 := back.step64
  unfold word at s64 ⊢
  rw [mem]
  exact s64

#print axioms Refilled.step64
end Alias29.U2752.HT3.Launch.Group
