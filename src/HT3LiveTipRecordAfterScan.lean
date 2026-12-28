import HT3LiveTipRecordApart

/-! Statement and proofs; built by the lead before landing.

A joined record at a valid slot destination survives any later state that agrees with the earlier one away
from the address of the frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_record_after_scan {t v : MachineState} {j : Nat} {d : Word} {l r : Word} {a : BitVec 256}
    {p : Nat} (record : JoinedRecord t d l r a p) (ok : slotOK d) (lo : 1 ≤ j) (hi : j < 824)
    (read : ∀ q, q ≠ Frames.addr j → v.getMem q = t.getMem q) : JoinedRecord v d l r a p :=
  record.move (fun q hq => read q (tip_record_apart ok lo hi q hq))

#print axioms tip_record_after_scan
end Alias29.U2752.HT3.Launch.Group
