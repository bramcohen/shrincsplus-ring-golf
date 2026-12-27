import SignOwnerThirdRevisit
import SignMenuRecordValue

/-! Statement and proofs; built by the lead before landing.

A menu record is kept by every later state that keeps its three words: the low and high root words
and the label word at the offset 24. The transport is exported with its numeric bounds, so the
parent value of the root and its radix bound hold at the later state. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false

theorem MenuRecord.transport {s t : MachineState} {x : Word} {a : BitVec 256}
    (r : MenuRecord s x a)
    (lo : t.getMem x = s.getMem x) (hi : t.getMem (x+8) = s.getMem (x+8))
    (key : t.getMem (x+24) = s.getMem (x+24)) : MenuRecord t x a := by
  refine ⟨lo.trans r.low, hi.trans r.high, ?_⟩
  rw [label, TopSeek.word, show alignToDword (BitVec.ofNat 64 24) = 24 from rfl, key]
  exact r.key

theorem MenuRecord.transport_value {s t : MachineState} {x : Word} {a : BitVec 256}
    (r : MenuRecord s x a)
    (lo : t.getMem x = s.getMem x) (hi : t.getMem (x+8) = s.getMem (x+8))
    (key : t.getMem (x+24) = s.getMem (x+24)) :
    HT3.value (PathWire.words t x).1 (PathWire.words t x).2 = (PathMerge.parent a).toNat ∧
      HT3.value (PathWire.words t x).1 (PathWire.words t x).2 < 131 * 2^120 :=
  ⟨(r.transport lo hi key).value_eq, (r.transport lo hi key).value_lt⟩

#print axioms MenuRecord.transport
#print axioms MenuRecord.transport_value
end Alias29.U2752.Signer.Scan.Attached.Route
