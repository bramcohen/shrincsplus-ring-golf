import HT3LiveOpenFinish

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the end word of an open row is below
the installed limit, as natural numbers. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_open_end_bound {j : Nat} (ok : openRow w j) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    (TopSeek.word u (Frames.addr j) 4).toNat <
      (((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64).toNat := by
  rw [live_open_finish ok fields mem]
  have h := ok.2.2.2.2.2
  unfold BitVec.ult at h
  exact of_decide_eq_true h

#print axioms live_open_end_bound
end Alias29.U2752.HT3.Launch.Group
