import HT3LazyComparedLink
import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

A built odd child keeps the saved-link word out of the parent writes of its frame, the earlier writes
and the writes of the child: the two parent words lie in the frame area below the saved link. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u v : MachineState} {w ws : List Word} {j : Nat} {r : Word}

theorem Built.parent_link (b : Built m s u v w ws (2*j+1) r) :
    0xb2000 ∉ parentWrites j ++ (ws ++ w) := by
  have lim := b.bounds.2
  have current := Frames.addr_nat (j := j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  have bound : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have rest := b.compare_link
  have top : (0xb2000 : Word).toNat = 0xb2000 := rfl
  intro mem
  simp only [parentWrites,List.cons_append,List.nil_append,List.mem_cons] at mem
  rcases mem with e|e|old
  · have h := congrArg BitVec.toNat e
    omega
  · exact rest (List.mem_cons.mpr (.inl e))
  · exact rest (List.mem_cons.mpr (.inr old))

#print axioms Built.parent_link
end Alias29.U2752.HT3.Launch.Group
