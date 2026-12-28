import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

For a valid slot destination, a memory guarantee below it that excludes the frame address gives the
parent word of the frame in the later state as in the earlier one. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_parent_read {y u : MachineState} {a : Word} {j : Nat} (h2 : 2 ≤ j) (hj : j < 824)
    (slot : slotOK a)
    (keep : ∀ q : Word, 0x2060 ≤ q.toNat → q.toNat < a.toNat → q ≠ addr j → y.getMem q = u.getMem q) :
    y.getMem (addr j + 16) = u.getMem (addr j + 16) := by
  obtain ⟨node,_⟩ := frame_bounds (j := j) (by omega) hj
  have cur := Frames.addr_nat (j := j) (by omega)
  have low := slot.1
  have n16 : (16 : Word).toNat = 16 := rfl
  have plus : (addr j + 16).toNat = (addr j).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (by omega),n16]
  apply keep _ (by omega) (by omega)
  intro eq
  have t := congrArg BitVec.toNat eq
  omega

#print axioms tip_parent_read
end Alias29.U2752.HT3.Launch.Group
