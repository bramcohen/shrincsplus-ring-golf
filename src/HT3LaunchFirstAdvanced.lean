import HT3LaunchAfterAppendLoaded2752
import HT3LaunchLazyLoaded2752
import HT3LaunchSigner2752

/-! Statement and proofs; built by the lead before landing.

From the first signer state, the append at frame 64 and the advance after it, in one execution. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem First.advanced {sk : SecretKey} {h : Hash} {s : MachineState} (first : First sk h s) :
    ∃ x z y t f r i k j, r ≤ 30 ∧ Runs .sign h s z (1267+r) (3178+r) 13 ∧
      Advanced .sign h s x z y t f i k j ∧
      Runs .sign h s f (1267+r+k+j) (3178+r+(k+294)+(j+147)) 16 := by
  obtain ⟨x, z, y, t, r, i, k, path, le, front, a⟩ := Loaded.after_append64 first
  obtain ⟨f, j, b⟩ := advance a first
  exact ⟨x, z, y, t, f, r, i, k, j, le, front, b, LeafAll.join path b.run⟩

#print axioms First.advanced
end Alias29.U2752.HT3.Launch.Group.Lazy
