import SignLogCapFrame2752
import SignLogCapRowIndex2752
import SignLogOrders2752
import SignOwnerOfferHash
import SignUpperOfferHash
import Alias29StartBase

/-! See docs/reduction/SignLogCapPacket2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Fields)
open Attached.Route.LowerCall (parent)
open TargetStages (rowIndex basePlace)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit upperDigits digit_bound upper_bound payload)
open Uniform2752.GiveUp.LogRows.Orders (Label wire pack payload_pack)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {p : Place} {l : Layer} {s d : MachineState} {x : Uniform2752.GiveUp.LogRows.Orders.Label × Uniform2752.GiveUp.LogRows.Orders.Label}

structure Limbs (s : MachineState) (x : Uniform2752.GiveUp.LogRows.Orders.Label × Uniform2752.GiveUp.LogRows.Orders.Label) : Prop where
  left0 : s.getMem (s.getReg .x17) = wire x 0
  left1 : s.getMem (s.getReg .x17 + 8) = wire x 1
  right0 : s.getMem (s.getReg .x18) = wire x 2
  right1 : s.getMem (s.getReg .x18 + 8) = wire x 3

structure FieldsAt (s : MachineState) (p : Place) : Prop where
  pos : (s.getMem 4320).toNat = Keys.pos p
  digitAt : ∀ i : Fin 4, s.getMem (BitVec.ofNat 64 (4328+8*i.val)) = BitVec.ofNat 64 (digit p i)

theorem fields (coords : Stores.Decoded d p) (mem : ∀ q, Fields q → s.getMem q = d.getMem q) :
    FieldsAt s p := by
  constructor
  · rw [mem 4320 (by unfold Fields; decide)]
    exact packed_pos coords
  · intro i
    rw [mem _ (by fin_cases i <;> unfold Fields <;> decide)]
    fin_cases i
    · exact coords.first
    · exact coords.column
    · exact coords.slot
    · exact coords.row

theorem tag (p : Place) (i : Fin 4) :
    (BitVec.ofNat 64 (digit p i) <<< (12 : Nat)) ||| BitVec.ofNat 64 (4+256*i.val) =
      BitVec.ofNat 64 (digit p i * 4096 + (4+256*i.val)) := by
  have bound := digit_bound p i
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show digit p i < 2^64 by omega),
    Nat.mod_eq_of_lt (show digit p i <<< 12 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show 4+256*i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show digit p i * 4096 + (4+256*i.val) < 2^64 by omega),
    Nat.or_comm,nat_lor_eq_add_of_shift (by omega)]
  omega

theorem shifted (f : FieldsAt s p) (i : Fin 4) :
    s.getMem 4320 >>> ([9,19,28,37] : List ℕ)[i.val]'(by change i.val < 4; exact i.isLt) =
      BitVec.ofNat 64 (upperDigits p i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,f.pos,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (upper_bound p i)]
  unfold Keys.pos
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  have := p.2.2.2.isLt
  fin_cases i <;> simp [upperDigits] <;> omega

theorem owner (f : FieldsAt s p) (a : Limbs s x) :
    Stores.OwnerOffer.query s =
      OfferClass.packet 0 (digit p 0) (upperDigits p 0) (payload (pack x)) := by
  rw [payload_pack]
  unfold Stores.OwnerOffer.query OfferClass.packet
  congr 1
  funext j
  match j with
  | 0 =>
    change (s.getMem 4328 <<< (12 : Nat)) ||| 4 = _
    rw [show s.getMem 4328 = BitVec.ofNat 64 (digit p 0) from f.digitAt 0]
    exact tag p 0
  | 1 => exact shifted f 0
  | 2 => exact a.left0
  | 3 => exact a.left1
  | 4 => exact a.right0
  | 5 => exact a.right1
  | _+6 => rfl

theorem lower_at (f : FieldsAt s p) (a : Limbs s x) :
    Stores.UpperOffer.query (parent l) s = OfferClass.packet (rowIndex l).val
      (digit p (rowIndex l)) (upperDigits p (rowIndex l)) (payload (pack x)) := by
  rw [payload_pack]
  unfold Stores.UpperOffer.query OfferClass.packet
  congr 1
  funext j
  match j with
  | 0 =>
    change (s.getMem (BitVec.ofNat 64 (4328+8*(rowIndex l).val)) <<< (12 : Nat)) |||
      (parent l).tag = _
    rw [f.digitAt]
    have ht := tag p (rowIndex l)
    cases l <;> exact ht
  | 1 =>
    have sh := shifted f (rowIndex l)
    cases l <;> exact sh
  | 2 => exact a.left0
  | 3 => exact a.left1
  | 4 => exact a.right0
  | 5 => exact a.right1
  | _+6 => rfl

theorem lower (f : FieldsAt s (basePlace p l)) (a : Limbs s x) :
    Stores.UpperOffer.query (parent l) s = OfferClass.packet (rowIndex l).val
      (digit p (rowIndex l)) (upperDigits p (rowIndex l)) (payload (pack x)) := by
  cases l <;> exact lower_at f a

#print axioms fields
#print axioms tag
#print axioms shifted
#print axioms owner
#print axioms lower_at
#print axioms lower
end Alias29.U2752.SignerLog.Scan.OfferWire
