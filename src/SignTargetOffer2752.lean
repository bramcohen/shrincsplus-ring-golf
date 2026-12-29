import SignTargetRegions2752
import SignMenuRoute2752
import SignUpperOfferHash
import SignOwnerOfferHash

/-! The judge requests of the four physical handlers. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Alias29.U2752.MaskClasses
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_mk frame_none)
open Alias29.U2752.OfferClass (offerOf offerWords judgeAddr)
open Uniform2752.Reuse.Mask (Addr treeAddr treeAddr_suffix treeAddr_top)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def branchNo (p : Place) := p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)
def position (p : Place) := p.1.val + 512 * branchNo p

theorem branch_addr (p : Place) : treeAddr 0 (branchNo p) = some (.branch p.2) := by
  have h : branchNo p % 1024 < 992 ∧ branchNo p / 1024 < 512 * 412 := by
    unfold branchNo
    omega
  simp only [treeAddr, show (0:ℕ) ≠ 2 by decide, show (0:ℕ) ≠ 1 by decide,
    if_false, if_true, dif_pos h]
  refine congrArg (fun b => some (Addr.branch b))
    (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      simp only [branchNo] <;> omega

theorem leaf_addr (p : Place) : posAddr (position p) = some (.leaf p) := by
  have h : position p / 2^9 % 1024 < 992 ∧ position p / 2^28 < 412 := by
    unfold position branchNo
    omega
  rw [posAddr, dif_pos h]
  refine congrArg (fun b => some (Addr.leaf b))
    (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))) <;>
      simp only [position, branchNo] <;> omega

def Judge (q : Query) (a : Addr) : Prop :=
  unpackWord q.2 0 ≠ 3 ∧ row2752 q = some a

theorem judge_words (w : ℕ → Word) (l i j : ℕ) (hl : l < 4) (a : Addr)
    (hw : (w 0).toNat = i * 4096 + (4 + 256*l)) (hp : (w 1).toNat = j)
    (ha : judgeAddr2752 ⟨l,i,j⟩ = some a) :
    Judge (mkQuery 1 (by decide) w) a := by
  have ne : (w 0).toNat ≠ 3 := by omega
  have tag : (w 0).toNat % 256 = 4 := by omega
  have level : (w 0).toNat / 256 % 16 = l := by omega
  have leaf : (w 0).toNat / 4096 = i := by omega
  have offer : offerOf (mkQuery 1 (by decide) w) = some ⟨l,i,j⟩ := by
    unfold offerOf
    rw [frame_none _ ne]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [if_neg (by simp [mkQuery]), query_word 1 (by decide) _ (by decide),
      query_word 1 (by decide) _ (by decide), offerWords, if_pos ⟨tag,by omega⟩, level, leaf, hp]
  constructor
  · rw [query_word 1 (by decide) _ (by decide)]
    exact fun e => ne (congrArg BitVec.toNat e)
  · have cls : classifyQuery (mkQuery 1 (by decide) w) =
        .offer ((w 0).toNat / 4096 % 16 % 4) := by
      rw [classify_mk _ ne]
      simp only [classifyWords,tag]
      rfl
    have row : offerAddr2752 (mkQuery 1 (by decide) w) = some a := by
      rw [offerAddr2752, offer, Option.bind_some, ha]
    rw [row2752,kindRow,cls,row]
    rfl

theorem tag_word (i l : ℕ) (hi : i < 1024) (hl : l < 4) :
    ((BitVec.ofNat 64 i <<< (12 : ℕ)) ||| BitVec.ofNat 64 (4+256*l)).toNat =
      i * 4096 + (4+256*l) := by
  have small : i <<< 12 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show 4+256*l < 2^64 by omega), Nat.or_comm,
    nat_lor_eq_add_of_shift (by omega)]
  omega

/-- The path cursor has already changed by the time of a lower offer. -/
structure CoordinatesAt (u : MachineState) (p : Place) : Prop where
  first : u.getMem 4328 = BitVec.ofNat 64 p.1.val
  column : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val
  slot : u.getMem 4344 = BitVec.ofNat 64 p.2.2.1.val
  row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val
  packed : u.getMem 4320 = Stores.packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
    (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)

theorem coordinates_saved {A : Word → Prop} {old decoded s : MachineState} {p : Place}
    {n b : ℕ} (h : Attached.Route.Saved A old decoded p n b s) : CoordinatesAt s p where
  first := (h.fields 4328 (by unfold Attached.Route.Fields; decide)).trans h.coords.first
  column := (h.fields 4336 (by unfold Attached.Route.Fields; decide)).trans h.coords.column
  slot := (h.fields 4344 (by unfold Attached.Route.Fields; decide)).trans h.coords.slot
  row := (h.fields 4352 (by unfold Attached.Route.Fields; decide)).trans h.coords.row
  packed := (h.fields 4320 (by unfold Attached.Route.Fields; decide)).trans h.coords.packed

theorem position_word {s : MachineState} {p : Place} (d : CoordinatesAt s p) :
    (s.getMem 4320).toNat = position p := by
  rw [d.packed, Stores.packCoords]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have sub (x n : ℕ) (hx : x < 1024) (hn : n ≤ 28) :
      ((x % 2^64) <<< n) % 2^64 = x <<< n := by
    have bound : x <<< n < 2^64 := by
      rw [Nat.shiftLeft_eq]
      exact lt_of_le_of_lt (Nat.mul_le_mul (show x ≤ 1024 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hn)) (by decide)
    rw [Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt bound]
  rw [sub _ 9 (by omega) (by decide),sub _ 19 (by omega) (by decide),
    sub _ 28 (by omega) (by decide),Nat.mod_eq_of_lt (show p.1.val < 2^64 by omega),
    nat_lor_eq_add_of_shift (k := 9) (by omega),nat_lor_eq_add_of_shift (k := 19) (by omega),
    nat_lor_eq_add_of_shift (k := 28) (by omega)]
  unfold position branchNo
  omega

theorem upper_offer {s : MachineState} {p : Place} (d : CoordinatesAt s p)
    (l : Stores.UpperOffer.Tree) :
    Judge (Stores.UpperOffer.query l s) (addr l.idx p) := by
  have pos := position_word d
  cases l with
  | one =>
    refine judge_words (Stores.UpperOffer.words .one s) 1 p.2.1.val (p.2.2.1.val + 512*p.2.2.2.val) (by decide) _ ?_ ?_ ?_
    · change ((s.getMem 4336 <<< (12:ℕ)) ||| BitVec.ofNat 64 (4+256*1)).toNat = _
      rw [d.column]
      exact tag_word _ _ (by omega) (by decide)
    · change (s.getMem 4320 >>> (19:ℕ)).toNat = _
      rw [BitVec.toNat_ushiftRight,pos,Nat.shiftRight_eq_div_pow]
      unfold position branchNo
      omega
    · exact branch_addr p
  | two =>
    refine judge_words (Stores.UpperOffer.words .two s) 2 p.2.2.1.val p.2.2.2.val (by decide) _ ?_ ?_ ?_
    · change ((s.getMem 4344 <<< (12:ℕ)) ||| BitVec.ofNat 64 (4+256*2)).toNat = _
      rw [d.slot]
      exact tag_word _ _ (by omega) (by decide)
    · change (s.getMem 4320 >>> (28:ℕ)).toNat = _
      rw [BitVec.toNat_ushiftRight,pos,Nat.shiftRight_eq_div_pow]
      unfold position branchNo
      omega
    · exact treeAddr_suffix p.2.2
  | three =>
    refine judge_words (Stores.UpperOffer.words .three s) 3 p.2.2.2.val 0 (by decide) _ ?_ ?_ ?_
    · change ((s.getMem 4352 <<< (12:ℕ)) ||| BitVec.ofNat 64 (4+256*3)).toNat = _
      rw [d.row]
      exact tag_word _ _ (by omega) (by decide)
    · change (s.getMem 4320 >>> (37:ℕ)).toNat = _
      rw [BitVec.toNat_ushiftRight,pos,Nat.shiftRight_eq_div_pow]
      unfold position branchNo
      omega
    · exact treeAddr_top p.2.2.2

theorem owner_offer {s : MachineState} {p : Place} (d : CoordinatesAt s p) :
    Judge (Stores.OwnerOffer.query s) (.leaf p) := by
  refine judge_words (Stores.OwnerOffer.words s) 0 p.1.val (branchNo p)
    (by decide) _ ?_ ?_ ?_
  · change ((s.getMem 4328 <<< (12:ℕ)) ||| BitVec.ofNat 64 (4+256*0)).toNat = _
    rw [d.first]
    exact tag_word _ _ (by omega) (by decide)
  · change (s.getMem 4320 >>> (9:ℕ)).toNat = _
    rw [BitVec.toNat_ushiftRight,position_word d,Nat.shiftRight_eq_div_pow]
    unfold position
    omega
  · change posAddr (p.1.val % 512 + 512 * branchNo p) = some (.leaf p)
    rw [Nat.mod_eq_of_lt p.1.isLt]
    exact leaf_addr p

end
end Alias29.U2752.Signer.Scan.TargetStages
