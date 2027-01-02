import SignLogUpperPredictor2752
import SignLogCapPacket2752

/-! See SignLogUpperRead2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached (resultPC)
open Signer.Scan.Attached.Route (Request Fields)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (basePlace rowIndex)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {i : ℕ} {p : Place} {o : MachineState}

theorem limb_low (r : Rec) : r.lo = BitVec.ofNat 64 (valOf r).val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change r.lo.toNat = (r.lo.toNat + 2^64 * r.hi.toNat) % 2^64
  omega

theorem limb_high (r : Rec) : r.hi = BitVec.ofNat 64 ((valOf r).val / 2^64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change r.hi.toNat = ((r.lo.toNat + 2^64 * r.hi.toNat) / 2^64) % 2^64
  omega

theorem limbs_of_records {a b : Rec}
    (left : RecAt s (s.getReg .x17) a) (right : RecAt s (s.getReg .x18) b) :
    OfferWire.Limbs s (valOf a,valOf b) :=
  ⟨left.lo.trans (limb_low a),left.hi.trans (limb_high a),
    right.lo.trans (limb_low b),right.hi.trans (limb_high b)⟩

theorem physical_slot (r : Realizes l I H s) (lo : 2 ≤ j) (hi : j < count l)
    (lt : i < (H.frame j).recs.length) :
    RecAt s (recAddr l j i) (slot (H.frame j).recs i) := by
  rw [slot_eq lt]
  exact r.recs j lo hi i lt

theorem recover_link (hi : j < count l) (lt : i < capacity l j) :
    ((recAddr l j i + 28).truncate 32).zeroExtend 64 = recAddr l j i + 28 := by
  have fit := lists_fit hi
  have off := rec_off (l := l) (off := 28) hi lt (by decide)
  rw [show (28 : Word).toNat = 28 from rfl] at off
  exact ze_trunc _ (by omega)

theorem root_limbs (hit : RootHit l I H s) (lt : i < (H.frame (H.pa 1)).recs.length)
    (link : (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32) :
    OfferWire.Limbs s (rootPair H i) := by
  obtain ⟨y,mem,saved,left,right⟩ := hit.partner
  have hi := pa_bound l H
  have lo : 2 ≤ H.pa 1 := by unfold Heap.pa; omega
  have room := hit.real.room _ lo hi
  obtain ⟨ext,nz⟩ := tagged_link hi room mem
  have eq : y = recAddr l (H.pa 1) i := by
    have e : y + 28 = recAddr l (H.pa 1) i + 28 := by
      rw [← ext,← saved,link,recover_link hi (Nat.lt_of_lt_of_le lt room)]
    exact add_right_cancel e
  subst y
  have made : H.made none 1 := .inl (fun e => nz (saved.symm.trans e))
  have four := count_four l
  have drawn := hit.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at drawn
  have sup := physical_slot hit.real (j := H.dr 1) (i := (H.frame 1).step/2)
    (by unfold Heap.dr; omega) (by unfold Heap.dr; omega) (by omega)
  have part := physical_slot hit.real lo hi lt
  unfold rootPair candidate orient
  split
  next odd =>
    rw [if_pos odd] at left right
    rw [← left] at part
    rw [← right] at sup
    exact limbs_of_records part sup
  next even =>
    rw [if_neg even] at left right
    rw [← left] at sup
    rw [← right] at part
    exact limbs_of_records sup part

#print axioms limb_low
#print axioms limb_high
#print axioms limbs_of_records
#print axioms physical_slot
#print axioms recover_link
#print axioms root_limbs
end Alias29.U2752.LogHeap.Logical.Upper
