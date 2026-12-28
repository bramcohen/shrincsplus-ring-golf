import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

A comparison whose two labels differ ends at the seek of the same frame with STEP two and a zero
cursor, so the row is drained: the comparison keeps all memory but the step word and the scratch
registers. -/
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

variable {m : Mode} {s u v : MachineState} {j : Nat} {l r : Word} {w : List Word}

theorem Compared.drained (c : Compared m u v j l r) (miss : TopSeek.label u r ≠ TopSeek.label u l)
    (seek : Seeking m s v ((addr j+24) :: w) j) : Drained m s u v w j := by
  rcases c.outcome with hit|⟨_,_,step,cursor⟩
  · exact absurd hit.1 miss
  · exact ⟨seek,step,cursor,c.keep,c.regs⟩

#print axioms Compared.drained
end Alias29.U2752.HT3.Launch.Group
