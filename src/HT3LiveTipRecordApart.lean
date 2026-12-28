import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

The four words of a record at a valid slot destination lie above the frame area, so none of them is the
address of a frame of index at least 1. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
set_option autoImplicit false

theorem tip_record_apart {j : Nat} {d : Word} (ok : slotOK d) (lo : 1 ≤ j) (hi : j < 824) :
    ∀ q ∈ [d,d+8,d+16,d+24], q ≠ addr j := by
  have node := (frame_bounds (j := j) lo hi).2
  have cur := Frames.addr_nat (j := j) (by omega)
  obtain ⟨dlo,dhi,dal⟩ := ok
  have n8 : (8 : Word).toNat = 8 := rfl
  have n16 : (16 : Word).toNat = 16 := rfl
  have n24 : (24 : Word).toNat = 24 := rfl
  intro q mem eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have t := congrArg BitVec.toNat eq
  rcases mem with rfl|rfl|rfl|rfl
  · omega
  · rw [BitVec.toNat_add_of_lt (by omega),n8] at t
    omega
  · rw [BitVec.toNat_add_of_lt (by omega),n16] at t
    omega
  · rw [BitVec.toNat_add_of_lt (by omega),n24] at t
    omega

#print axioms tip_record_apart
end Alias29.U2752.HT3.Launch.Group
