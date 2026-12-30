import SignLogRingRead2752
import SignLogRetainedOrder2752
import SignLogA5Stamp2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan
variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem Retained.rowSeed (r : Retained x d₀ w₀ z₀ s i) : x.rowIndex = Forward.seed r.a := by
  have same : BitVec.ofNat 64 (Forward.seed r.a) = BitVec.ofNat 64 x.rowIndex := r.ownerDir
  have lt : x.rowIndex < 2^64 := by
    have h := PathWire.owner_bound x.a (PathWire.profile x.p)
    rw [PathWire.height_eq] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have small := Forward.seed_small r.a
  have e := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (show Forward.seed r.a < 2^64 by omega)] at e
  exact e.symm

theorem Retained.rowTag (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b) :
    (RingWalk.fields r.a r.wire).header = Stores.RingMeta.header z := by
  change (Verifier.RingDigits.metadata (fun _ => 0) r.a 4320 <<< (8 : ℕ)) ||| 231#64 =
    (z.getMem 4320 <<< (8 : ℕ)) ||| 231#64
  rw [f.ring.fields 4320 (.inl (by decide)),f.ring.coords.packed]
  unfold Verifier.RingDigits.metadata Verifier.RingDigits.positions
  rw [r.place] <;> rfl

theorem Retained.rowHeader (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b) :
    (RingWalk.fields r.a r.wire).header.toNat = 256 * Packets.pos x.p + 231 := by
  have lim := Packets.pos_lt x.p
  rw [r.rowTag f,Stores.RingMeta.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,RingRows.ringPosition f.ring,Nat.mod_eq_of_lt (by omega)]
  change (Packets.pos x.p * 2^8 ||| 231) = _
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 231 < 2^8 by decide),
    Nat.shiftLeft_eq]
  omega

theorem Front.rowNonce (f : Front x d w y u z a b) (launch : Launch x d w) :
    a.getMem 0x70cf8 = 0 ∧ a.getMem 0x70d00 = 0 := by
  obtain ⟨pr,_,_,trail,_,_⟩ := f.trail
  have zero := trail.blank launch.blank
  exact ⟨(f.pair.first.storage 0x70cf8 (.inr (.inr (by decide)))).trans
      (zero 0x70cf8 (by decide)),
    (f.pair.first.storage 0x70d00 (.inr (.inr (by decide)))).trans
      (zero 0x70d00 (by decide))⟩

theorem Held.rowNonce (k : Held a b s i) (f : Front x d w y u z a b) (launch : Launch x d w) :
    s.getMem 0x70cf8 = 0 ∧ s.getMem 0x70d00 = 0 := by
  obtain ⟨mid,high⟩ := f.rowNonce launch
  exact ⟨(k.left 0x70cf8 (by decide)).trans mid,(k.left 0x70d00 (by decide)).trans high⟩

#print axioms Front.rowNonce
#print axioms Held.rowNonce
#print axioms Retained.rowSeed
#print axioms Retained.rowTag
#print axioms Retained.rowHeader
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
