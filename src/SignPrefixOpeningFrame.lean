import SignPrefixOpened
import SignOwnerScanFields

/-! Statement and proofs; built by the lead before landing.

The retained cells of the scan cover the menu interval and both unused nonce limbs, so the
bounds on the two menu records and the selected nonce read at the scan entry hold at the opening
state, and the two zero limbs stay zero. With the bounds of the chain bank at the completed root,
these give `HeadTrail.Opening` at the opening state, ready for `opened_of_opening`. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open PathWire (InMenu)
open Reveal.Opening (Row half quarter)
open OwnerFinish (bank)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {s u : MachineState}

theorem Retains.record_lt (keep : Retains s u) {x : Word} (e : InMenu x) {B : Nat}
    (h : (OwnerCodec.bytes (Reveal.Opening.record s x)).toNat < B) :
    (OwnerCodec.bytes (Reveal.Opening.record u x)).toNat < B := by
  have read (y : Word) (hy : y.toNat ≤ 40) : u.getMem (x+y) = s.getMem (x+y) := by
    obtain ⟨lo,hi,_⟩ := e
    apply keep
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Reveal.Opening.record,read 24 (by decide),read 32 (by decide),read 40 (by decide)]
  exact h

theorem Retains.nonce_lt (keep : Retains s u) {x : Word} (e : InMenu x)
    (h : (s.getWord32 (x+48)).toNat < 5) : (u.getWord32 (x+48)).toNat < 5 := by
  have h48 : (48 : Word).toNat = 48 := rfl
  have eq : u.getWord32 (x+48) = s.getWord32 (x+48) := by
    unfold MachineState.getWord32
    rw [keep]
    obtain ⟨lo,hi,_⟩ := e
    rw [alignToDword_toNat,BitVec.toNat_add,h48,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eq]
  exact h

theorem Retains.zero_limbs (keep : Retains s u) (mid : s.getMem 0x70cf8 = 0)
    (high : s.getMem 0x70d00 = 0) : u.getMem 0x70cf8 = 0 ∧ u.getMem 0x70d00 = 0 :=
  ⟨(keep _ (by decide)).trans mid, (keep _ (by decide)).trans high⟩

theorem Retains.opening {x y z : Word} (keep : Retains s u)
    (ex : InMenu x) (ey : InMenu y) (ez : InMenu z)
    (hx : Row.half.sibling u (u.getReg .x17) = x) (hy : Row.quarter.sibling u (half u) = y)
    (hz : quarter u = z)
    (bx : (OwnerCodec.bytes (Reveal.Opening.record s x)).toNat < 2^121 * 131)
    (by_ : (OwnerCodec.bytes (Reveal.Opening.record s y)).toNat < 2^121 * 131)
    (bn : (s.getWord32 (z+48)).toNat < 5)
    (choices : ∀ j d, (OwnerCodec.bytes (Reveal.lowerValue u (bank j d))).toNat < 2^121 * 131) :
    Attached.Route.HeadTrail.Opening u := by
  refine ⟨?_,?_,?_,choices⟩
  · rw [hx]
    exact keep.record_lt ex bx
  · rw [hy]
    exact keep.record_lt ey by_
  · rw [hz]
    exact keep.nonce_lt ez bn

#print axioms Retains.record_lt
#print axioms Retains.nonce_lt
#print axioms Retains.zero_limbs
#print axioms Retains.opening
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
