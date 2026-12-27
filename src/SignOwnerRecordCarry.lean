import SignOwnerInsertFrame
import SignOwnerLazyNext
import SignMenuRecordKeep

/-! Statement and proofs; built by the lead before landing.

A menu record at the left, right or third record of an owner height is kept by the insertion of the
first parent and, for the third menu, by the draw that follows it: the three words of the record
lie outside the record of the parent, outside the frame of the node and above the window of the
grandparent that the next draw may write. -/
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

theorem owner_record_far (h : Height) :
    ∀ r ∈ [h.leftRecord, h.rightRecord, thirdRecord h], ∀ k : Nat, (k = 0 ∨ k = 8 ∨ k = 24) →
      0x103000 ≤ (r + BitVec.ofNat 64 k).toNat := by
  intro r hr k hk
  cases h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> decide

theorem MenuRecord.keep_joined {h : Height} {q : Hash} {s t : MachineState} {x : Word}
    {a : BitVec 256} (m : MenuRecord s x a) (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (j : Stores.Owner.Joined h q s t) : MenuRecord t x a := by
  have w : ∀ k, (k = 0 ∨ k = 8 ∨ k = 24) →
      t.getMem (x + BitVec.ofNat 64 k) = s.getMem (x + BitVec.ofNat 64 k) := fun k hk => by
    obtain ⟨lo, ne, ap⟩ := owner_record_apart h x hx k hk
    exact j.keep_outside _ lo ne ap
  have w0 := w 0 (Or.inl rfl)
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at w0
  exact m.transport w0 (w 8 (Or.inr (Or.inl rfl))) (w 24 (Or.inr (Or.inr rfl)))

theorem MenuRecord.carry_third {h : Height} {q : Hash} {s t u : MachineState} {x : Word}
    {a : BitVec 256} {n : Nat} (m : MenuRecord s x a)
    (hx : x ∈ [h.leftRecord, h.rightRecord, thirdRecord h])
    (j : ThirdJoined h q s t) (d : NextDraw h t u n) : MenuRecord u x a := by
  have w : ∀ k, (k = 0 ∨ k = 8 ∨ k = 24) →
      u.getMem (x + BitVec.ofNat 64 k) = s.getMem (x + BitVec.ofNat 64 k) := fun k hk => by
    obtain ⟨lo, ne, ap⟩ := owner_record_apart h x hx k hk
    exact (d.outside _ (Or.inr (owner_record_far h x hx k hk))).trans (j.keep_outside _ lo ne ap)
  have w0 := w 0 (Or.inl rfl)
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at w0
  exact m.transport w0 (w 8 (Or.inr (Or.inl rfl))) (w 24 (Or.inr (Or.inr rfl)))

#print axioms owner_record_far
#print axioms MenuRecord.keep_joined
#print axioms MenuRecord.carry_third
end Alias29.U2752.Signer.Scan.Attached.Route
