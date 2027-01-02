import SignLogRingReadBits2752
import SignLogRingReadRoute2752
import SignLogRingReadTrace2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open Stores.RingMeta (position bits reduce item Ordinary read_pair read_digits)
open Attached.Route (height)
open RingRows (Frame Safe addr degree)
open RingRows.Twin (initial)
open RingRows.LogCharge (siblingTag guardTag)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ}

theorem ownerSeed (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) : (z.getMem 4368).toNat = Forward.seed r.a := by
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans x.scan.target.state
  have word : x.t.getMem 4160 = x.a.extractLsb' 0 64 := by
    rw [paid.memory]
    exact (LogCap.call x.scan).answer x.a 0 (by decide)
  obtain ⟨v,prior,_⟩ := Stores.to_attached paid.pc base
  have row := (PathWire.owner_words paid.pc base prior paid.args word).2
  rw [Stores.attached_eq paid.pc base prior] at row
  rw [f.ring.fields 4368 (.inl (by decide)),Stores.attached_eq' paid.pc base launch.decode,row]
  change (BitVec.ofNat 64 x.rowIndex).toNat = _
  rw [r.rowSeed,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Forward.seed_small _).trans (by decide : 64 < 2^64))

theorem depth_eq (r : Retained x d₀ w₀ z₀ s i) :
    Forward.depth r.a = (height x.p).value.toNat := by
  unfold Forward.depth Verifier.RingDigits.positions
  rw [r.place]
  dsimp only
  unfold Alias29.Images.Fields.height height
  split_ifs <;> rfl

theorem ownIndex (z : MachineState) (m : ℕ) : position z m = Forward.ownIndex z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [position,Forward.ownIndex,ih,ringBits]
    rfl

theorem metaWord (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w y u z a b)
    (launch : Launch x d w) (j : ℕ) (hi : j < 46) :
    Forward.RowWord (item z j) (Forward.seed r.a) (Forward.route r.a) j
      (z.getByte (Stores.RingMeta.capAt j)).toNat (Forward.value r.a j) := by
  have seed := ownerSeed r f launch
  have bound : (z.getMem 4368).toNat < 2049 := by rw [seed]; exact (Forward.seed_small _).trans (by decide)
  rw [← seed,← r.routeWord f launch,← r.rowDigit f launch j (by omega)]
  refine ⟨?_,?_,ringDirection z j,?_,?_⟩
  · rw [item,(read_pair _ _ _ _ _ _).1,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,ownIndex,Forward.own_nat bound]
    exact Nat.mod_eq_of_lt ((Forward.column_lt bound _ _).trans (by decide : 2049 < 2^16))
  · rw [item,(read_pair _ _ _ _ _ _).2,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,ownIndex,ringBits]
    change (Forward.reduce (Forward.next (Forward.ownIndex z j) (Forward.bits z j) ^^^ 1)).toNat % 2^16 = _
    rw [Forward.sibling_nat bound]
    exact Nat.mod_eq_of_lt ((Forward.sibling_lt _ _ _).trans (by decide : 2049 < 2^16))
  · rw [item,(read_digits _ _ _ _ _ _).1]
  · rw [item,(read_digits _ _ _ _ _ _).2]

#print axioms ownerSeed
#print axioms depth_eq
#print axioms ownIndex
#print axioms metaWord
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
