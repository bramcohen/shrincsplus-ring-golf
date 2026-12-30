import SignLogRingReadDigits2752
import VerifierForwardRead

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan
open Alias29.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.RingMeta (item bits slot)

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem Retained.routeWord (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) : (z.getMem 4360).toNat = Forward.route r.a := by
  have live := x.scan
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans live.target.state
  have words : Check.Words x.t r.a.val := by
    rw [← r.digest]
    unfold Check.Words
    rw [paid.memory,paid.memory,paid.memory,paid.memory]
    exact ⟨(LogCap.call live).answer x.a 0 (by decide),(LogCap.call live).answer x.a 1 (by decide),
      (LogCap.call live).answer x.a 2 (by decide),(LogCap.call live).answer x.a 3 (by decide)⟩
  let q : Alias29.Digest.Accepted :=
    ⟨r.a.val.toFin,r.a.property.1,r.a.property.2.1,r.a.property.2.2.1,
      r.a.property.2.2.2.trans_le (by decide)⟩
  have endpoint : d = decode x.t := Stores.attached_eq' paid.pc base launch.decode
  rw [f.ring.fields 4360 (.inl (by decide)),endpoint,Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.after_frame base 4360 (by decide),
    Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.suffix_tail]
  exact Fields.routeN _ _ (Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.pre_words base words) q.property

theorem ringBits (z : MachineState) (j : ℕ) : bits z j = Forward.bits z j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [bits,Forward.bits,ih]

theorem ringDirection (z : MachineState) (j : ℕ) :
    (extractByte (item z j) 4).toNat = Forward.direction (z.getMem 4360).toNat j := by
  let x := Stores.RingMeta.position z (j+1)
  let y := Stores.RingMeta.reduce (Stores.RingMeta.next (Stores.RingMeta.position z j) (bits z j) ^^^ 1)
  have byte : extractByte (item z j) 4 = (bits z j &&& 1).truncate 8 :=
    (Forward.unpack_row (z.getMem (slot j)) x y (bits z j &&& 1)
      (z.getByte (Stores.RingMeta.capAt j)) (z.getByte (Stores.RingMeta.digitAt j))).2.2.1
  rw [byte,ringBits,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Forward.bit_nat]
  exact Nat.mod_eq_of_lt ((Forward.direction_lt _ _).trans (by decide : 2 < 2^8))

theorem Retained.menuTurns (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (copy : KeptCopy a s) :
    (s.getByte 0x1444).toNat = Forward.direction (Forward.route r.a) 0 ∧
    (s.getByte 0x144c).toNat = Forward.direction (Forward.route r.a) 1 := by
  have read (j : ℕ) (hi : j < 2) :
      (extractByte (s.getMem (slot j)) 4).toNat = Forward.direction (Forward.route r.a) j := by
    have small : (slot j).toNat < 0x18f8 := by rw [slot,BitVec.toNat_ofNat]; omega
    rw [copy.inputs _ (.inl small),f.pair.first.ready.records j (by omega),
      ringDirection,r.routeWord f launch]
  exact ⟨read 0 (by decide),read 1 (by decide)⟩

#print axioms Retained.routeWord
#print axioms ringBits
#print axioms ringDirection
#print axioms Retained.menuTurns
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
