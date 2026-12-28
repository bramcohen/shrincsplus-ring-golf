import HT3LiveRowLimit

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, an end word below the installed
limit, as natural numbers, gives the unsigned comparison of the end word against the limit word. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_row_room {j : Nat} (fields : Frames.Fields j y) (h2 : 2 ≤ j) (hj : j < 412)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q)
    (fresh : untouched w (Frames.addr j + 8))
    (room : (TopSeek.word u (Frames.addr j) 4).toNat <
      (((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64).toNat) :
    (TopSeek.word u (Frames.addr j) 4).ult (TopSeek.word u (Frames.addr j) 8) = true := by
  rw [live_row_limit fields h2 hj mem fresh]
  unfold BitVec.ult
  exact decide_eq_true room

#print axioms live_row_room
end Alias29.U2752.HT3.Launch.Group
