import HT3LaunchGroupCompare2752

/-! Statement and proofs; built by the lead before landing.

The address of the step word of the parent frame is not the link word 0xb2000, so the history of a
built right child extended by that one store still avoids the link word. -/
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

variable {m : Mode} {s u v : MachineState} {w ws : List Word} {j : Nat} {r : Word}

theorem Built.compare_link (b : Built m s u v w ws (2*j+1) r) :
    0xb2000 ∉ (addr j + 24) :: (ws ++ w) := by
  have lim := b.bounds.2
  have current := Frames.addr_nat (j := j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  have bound : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  refine fun mem => ?_
  rcases List.mem_cons.mp mem with e|old
  · rw [← e] at bound
    change 0xb2000 = _ at bound
    omega
  · exact b.link old

#print axioms Built.compare_link
end Alias29.U2752.HT3.Launch.Group
