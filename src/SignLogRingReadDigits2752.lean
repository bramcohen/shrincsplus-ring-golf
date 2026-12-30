import SignLogRingReadIndex2752
import SignLogRingCompared2752
import VerifierRingDigits

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan
open Alias29.Images
open Stores.RingMeta (digitAt)
open Uniform2752.Digest (Accepted)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem suffixRead {s : MachineState} {A : Accepted}
    (words : Check.Words s A.val) (cs : FieldConstants s) (j : ℕ) (hj : j < 47) :
    ((Fields.suffix0 0x16dc s).getByte (digitAt j)).toNat = Forward.value A j := by
  let q : Alias29.Digest.Accepted :=
    ⟨A.val.toFin,A.property.1,A.property.2.1,A.property.2.2.1,
      A.property.2.2.2.trans_le (by decide)⟩
  have serial : (Fields.suffix0 0x16dc s).mem =
      Fields.serialize (Fields.st0 0x16dc s).mem (Alphabet.decode (Verifier.RingDigits.rankOf A)) := by
    rw [Fields.collect 0x16dc s cs.alphabet cs.divisor,
      Fields.indexFront words q.property,Fields.indexMid words q.property]
    exact (Fields.serializeEq _ q).symm
  exact Verifier.RingDigits.readDigit serial j hj

theorem decodedRead {s : MachineState} {A : Accepted}
    (base : s.getReg .x2 = 0x18d0) (words : Check.Words s A.val)
    (cs : FieldConstants s) (j : ℕ) (hj : j < 47) :
    ((decode s).getByte (digitAt j)).toNat = Forward.value A j := by
  have lo : (alignToDword (digitAt j)).toNat < 5168 := by
    rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [MachineState.getByte,Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.after_frame base _ lo]
  exact suffixRead (A := A) (Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.pre_words base words)
    (cs.keep fun q h => Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits.pre_frame base q (.inr h)) j hj

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem Retained.rowDigit (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (j : ℕ) (hj : j < 47) :
    (z.getByte (digitAt j)).toNat = Forward.value r.a j := by
  have live := x.scan
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans live.target.state
  have words : Check.Words x.t r.a.val := by
    rw [← r.digest]
    unfold Check.Words
    rw [paid.memory,paid.memory,paid.memory,paid.memory]
    exact ⟨(LogCap.call live).answer x.a 0 (by decide),(LogCap.call live).answer x.a 1 (by decide),
      (LogCap.call live).answer x.a 2 (by decide),(LogCap.call live).answer x.a 3 (by decide)⟩
  have oldHigh : Stores.Menu.High (initialState legacy2752 .sign (x.sk,x.m)) x.old := by
    have init : LogCap.tailEntry x.sk x.m = initialState legacy2752 .sign (x.sk,x.m) := legacy_initial _
    rw [← init]
    exact live.carry.high
  have before : FieldConstants x.t := by
    apply ((FieldConstants.initial (x.sk,x.m)).keep oldHigh).keep
    intro q hq
    apply paid.outside
    refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd hq (by decide)
  have bound : 5120 ≤ (alignToDword (digitAt j)).toNat ∧
      (alignToDword (digitAt j)).toNat < 5168 := by
    rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have endpoint : d = decode x.t := Stores.attached_eq' paid.pc base launch.decode
  rw [MachineState.getByte,f.ring.fields _ (.inr (.inl bound)),endpoint]
  exact decodedRead (A := r.a) base words before j hj

theorem Retained.menuDegrees (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (j : ℕ) (hj : j < 2) :
    Signer.MenuMiss.degree a j = Forward.value r.a j := by
  rw [Signer.MenuMiss.degree,f.pair.first.ready.fields 5120 (by decide) (by decide)]
  interval_cases j
  · exact r.rowDigit f launch 0 (by decide)
  · exact r.rowDigit f launch 1 (by decide)

#print axioms suffixRead
#print axioms decodedRead
#print axioms Retained.rowDigit
#print axioms Retained.menuDegrees
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
