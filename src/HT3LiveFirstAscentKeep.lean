import HT3LaunchUp2752

/-! Statement and proofs; built by the lead before landing.

The first ascent keeps every word of the frame window except the frame 128 step word and the frame 256 words. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstAscent.window_keep {m : Mode} {h : Hash} {s v : MachineState} (a : FirstAscent m h s v) :
    ∀ q : Word, 0x94000 ≤ q.toNat → q.toNat < 0x96080 → q ≠ addr 128 + 24 →
      q ≠ addr 256 → q ≠ addr 256 + 24 → v.getMem q = s.getMem q := by
  obtain ⟨u,_,frame,_,back⟩ := a.trace
  intro q lo hi n x y
  exact (back.keep q n).trans (frame.keep q lo hi x y)

#print axioms FirstAscent.window_keep
end Alias29.U2752.HT3.Launch
