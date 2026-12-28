import KeygenHandoffPairSlotBound256
import HT3LaunchInsert2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair and the first insertion, every word of the retained bank
is as it was at the handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.first_insert_marks {sk : SecretKey} {s t u : MachineState} {a : BitVec 256}
    (h : Handoff0 sk s) (pair : HT3.Launch.FirstPair .keygen s t) (safe : HT3.Launch.PairKept s t)
    (inserted : HT3.Matched.Inserted (LeafAll.caller .keygen) t u a 0 1) :
    ∀ q, Retained.Bank q → u.getMem q = s.getMem q := by
  intro q bank
  exact (pair.marks inserted (h.pair_slot_bound256 pair safe) q bank).trans
    (pair.keep q (le_trans (by decide) bank.1))

#print axioms Handoff0.first_insert_marks
end Alias29.U2752.KeygenPath
