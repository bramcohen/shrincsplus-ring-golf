import HT3LaunchLeftCompare2752

/-! Statement and proofs; built by the lead before landing.

The compare of the left partner keeps every label whose record lies away from the compared frame word. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.label_keep {m : Mode} {u v : MachineState} {j : Nat} {d r p : Word}
    (c : LeftCompared m u v j d r) (ne : p + 24 ≠ Frames.addr j + 24) :
    TopSeek.label v p = TopSeek.label u p := by
  have eq : v.getMem (p + 24) = u.getMem (p + 24) := c.keep _ ne
  have ev : TopSeek.label v p = (extractWord32 (v.getMem (p + 24)) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have eu : TopSeek.label u p = (extractWord32 (u.getMem (p + 24)) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [ev, eu, eq]

#print axioms LeftCompared.label_keep
end Alias29.U2752.HT3.Launch.Group
