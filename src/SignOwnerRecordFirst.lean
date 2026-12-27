import SignOwnerRecordCarry
import SignMenuAfterPair

/-! Statement and proofs; built by the lead before landing.

The records of the first menu are kept by the steps that follow the second menu. Every step that
only changes memory below `0x101000` or in the window `[0x101000, 0x103000)` of the frames keeps a
menu record at the left, right or third record of an owner height, since these lie above
`0x103000`. The return to the right record also keeps the whole left record by its own frame
equation. -/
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

theorem MenuRecord.keep_away {h : Height} {s t : MachineState} {x : Word} {a : BitVec 256}
    (m : MenuRecord s x a) (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (away : ∀ y : Word, (y.toNat < 0x101000 ∨ 0x103000 ≤ y.toNat) → t.getMem y = s.getMem y) :
    MenuRecord t x a := by
  have w : ∀ k, (k = 0 ∨ k = 8 ∨ k = 24) →
      t.getMem (x + BitVec.ofNat 64 k) = s.getMem (x + BitVec.ofNat 64 k) := fun k hk =>
    away _ (Or.inr (owner_record_far h x hx k hk))
  have w0 := w 0 (Or.inl rfl)
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at w0
  exact m.transport w0 (w 8 (Or.inr (Or.inl rfl))) (w 24 (Or.inr (Or.inr rfl)))

theorem MenuRecord.keep_compared {h : Height} {s t : MachineState} {x : Word} {a : BitVec 256}
    (m : MenuRecord s x a) (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (c : Stores.Owner.Compared h s t) : MenuRecord t x a :=
  m.keep_away hx c.outside

theorem MenuRecord.keep_draw {h : Height} {s t : MachineState} {x : Word} {a : BitVec 256}
    (m : MenuRecord s x a) (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (d : Draw h s t) : MenuRecord t x a :=
  m.keep_away hx d.outside

theorem MenuRecord.keep_next {h : Height} {s t : MachineState} {x : Word} {a : BitVec 256}
    {n : Nat} (m : MenuRecord s x a) (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (d : NextDraw h s t n) : MenuRecord t x a :=
  m.keep_away hx d.outside

#print axioms MenuRecord.keep_away
#print axioms MenuRecord.keep_compared
#print axioms MenuRecord.keep_draw
#print axioms MenuRecord.keep_next
end Alias29.U2752.Signer.Scan.Attached.Route
