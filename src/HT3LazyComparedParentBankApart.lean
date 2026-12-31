import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

The two parent writes of a frame of index at least 1 lie below every address of the retained bank. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem parent_bank_apart {j : Nat} (lo : 1 ≤ j) (hi : j < 824) {q : Word}
    (bank : Retained.Bank q) : q ∉ parentWrites j := by
  have bounds := (frame_bounds (j := j) lo hi).2
  have n : (24 : Word).toNat = 24 := rfl
  have plus : (addr j + 24).toNat = (addr j).toNat + 24 := by
    have e := Frames.addr_nat (j := j) (by omega)
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have low := bank.1
  intro mem
  simp only [parentWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e
  · have t := congrArg BitVec.toNat e
    omega
  · have t := congrArg BitVec.toNat e
    omega

#print axioms parent_bank_apart
end Alias29.U2752.HT3.Launch.Group
