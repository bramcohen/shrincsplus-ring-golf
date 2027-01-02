import SignLogA5MenuChain2752
import SignMenuQuarterLinks
import Alias29TreeMul

/-! Concrete cache addresses, credit and mark size. See SignLogA5MenuCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuChain (Triple load unpack walk spec absorb)
open Alias29.Images.FieldTree (or57')
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

abbrev Slot (d : Height) := Fin d.count × Fin 70
variable {d : Height} {x y : Slot d} {L M : Finset (Slot d)} {s t : MachineState}

def addrOf (x : Slot d) : Word := Stores.Menu.ptr (128*x.1.val+x.2.val)
def quarterSlot (o : Fin d.count) (i j : Fin 2) (n : Fin 5) : Slot d :=
  (o,⟨5*(2*i.val+j.val)+n.val,by omega⟩)
def halfSlot (o : Fin d.count) (i : Fin 2) (k : Fin 25) : Slot d :=
  (o,⟨20+25*i.val+k.val,by omega⟩)

theorem address (x : Slot d) :
    (addrOf x).toNat = 0x80000 + 8192*x.1.val + 64*x.2.val := by
  have := Stores.Owner.Heap.width d
  rw [addrOf,Stores.Menu.ptr,Stores.atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem quarterAddr (o : Fin d.count) (i j : Fin 2) (n : Fin 5) :
    addrOf (quarterSlot o i j n) = Signer.MenuMiss.quarter o.val i.val j.val n.val := by
  have := Stores.Owner.Heap.width d
  apply BitVec.eq_of_toNat_eq
  rw [address,Signer.MenuMiss.quarter,Signer.MenuMiss.menu,Signer.MenuMiss.w,BitVec.toNat_ofNat]
  simp only [quarterSlot]
  omega

theorem halfAddr (o : Fin d.count) (i : Fin 2) (k : Fin 25) :
    addrOf (halfSlot o i k) = Signer.MenuMiss.half o.val i.val k.val := by
  have := Stores.Owner.Heap.width d
  apply BitVec.eq_of_toNat_eq
  rw [address,Signer.MenuMiss.half,Signer.MenuMiss.menu,Signer.MenuMiss.w,BitVec.toNat_ofNat]
  simp only [halfSlot]
  omega

theorem cell (x : Slot d) : Signer.MenuMiss.Cell x.1.val 1 (addrOf x) := by
  have := Stores.Owner.Heap.width d
  constructor <;> simp only [address,Signer.MenuMiss.menu] <;> omega

theorem span (x : Slot d) :
    0x80000 ≤ (addrOf x).toNat ∧ (addrOf x).toNat+64 ≤ 0x100000 := by
  have := Stores.Owner.Heap.width d
  rw [address]
  omega

theorem inside (x : Slot d) : PathWire.InMenu (addrOf x) :=
  ⟨(span x).1,by have := span x; omega,(cell x).aligned⟩

theorem offset (x : Slot d) (k : Word) (hk : k.toNat < 64) :
    (addrOf x+k).toNat = (addrOf x).toNat+k.toNat :=
  BitVec.toNat_add_of_lt (by have := span x; omega)

theorem apart (ne : x ≠ y) :
    (addrOf x).toNat+64 ≤ (addrOf y).toNat ∨ (addrOf y).toNat+64 ≤ (addrOf x).toNat := by
  rw [address,address]
  have diff : x.1.val ≠ y.1.val ∨ x.2.val ≠ y.2.val := by
    by_contra! same
    exact ne (Prod.ext (Fin.ext same.1) (Fin.ext same.2))
  omega

def credit (L : Finset (Slot d)) := 267*(4480-L.card)

theorem bound (L : Finset (Slot d)) : L.card ≤ 4480 := by
  have lim := Finset.card_le_univ L
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at lim
  have := Stores.Owner.Heap.width d
  omega

theorem consume (cold : x ∉ L) : credit (insert x L) + 267 = credit L := by
  have h := bound (insert x L)
  rw [Finset.card_insert_of_notMem cold] at h
  rw [credit,credit,Finset.card_insert_of_notMem cold]
  omega

theorem decrease (sub : L ⊆ M) : credit M ≤ credit L := by
  have := Finset.card_le_card sub
  unfold credit
  omega

/-- A completed cache cell consumes one pair block and seven chain blocks. -/
def blockCredit (L : Finset (Slot d)) := 8 * (70*d.count - L.card)

theorem slotCount (L : Finset (Slot d)) : L.card ≤ 70*d.count := by
  have lim := Finset.card_le_univ L
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm d.count 70] at lim
  exact lim

theorem blockCredit_consume (cold : x ∉ L) : blockCredit (insert x L) + 8 = blockCredit L := by
  have size := slotCount (insert x L)
  rw [Finset.card_insert_of_notMem cold] at size
  rw [blockCredit,blockCredit,Finset.card_insert_of_notMem cold]
  omega

theorem blockCredit_decrease (sub : L ⊆ M) : blockCredit M ≤ blockCredit L := by
  have size := Finset.card_le_card sub
  unfold blockCredit
  omega

theorem blockCredit_empty (d : Height) : blockCredit (∅ : Finset (Slot d)) = 560*d.count := by
  simp only [blockCredit,Finset.card_empty,Nat.sub_zero,← Nat.mul_assoc] <;> rfl

def Small (x : Triple) := (x.hi ++ (x.mid ++ x.lo)).toNat < 2^121*131

private theorem limbs (lo m hi : Word) :
    (hi ++ (m ++ lo)).toNat = hi.toNat * 2^128 + (m.toNat * 2^64 + lo.toNat) := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (m ++ lo).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]

theorem smallUnpack (a : BitVec 256) : Small (unpack a) := by
  let lo := a.extractLsb' 0 64
  let m := a.extractLsb' 64 64
  let r := Signer.MenuChain.w ((a.extractLsb' 128 64).toNat % 131)
  have small : ((m <<< (7:Nat)) >>> (7:Nat)).toNat < 2^57 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (m <<< (7:Nat)).isLt
    omega
  have lim : r.toNat < 131 := by unfold r Signer.MenuChain.w; rw [BitVec.toNat_ofNat]; omega
  have := lo.isLt
  change ((r >>> (7:Nat)) ++ ((((m <<< (7:Nat)) >>> (7:Nat)) ||| (r <<< (57:Nat))) ++ lo)).toNat <
    2^121 * 131
  rw [limbs,or57' _ _ small,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem smallWalk (q : Hash) (hdr : Word) (base degree n : ℕ) (z : Triple) (hz : Small z) :
    Small (walk q hdr base degree n z).1 ∧ Small (walk q hdr base degree n z).2 := by
  induction n generalizing z with
  | zero => exact ⟨hz,hz⟩
  | succ n ih =>
    have tail := ih (absorb q hdr (Signer.MenuChain.serial base n) z Signer.MenuChain.zero)
      (smallUnpack _)
    rw [walk]
    dsimp only
    exact ⟨tail.1,by split <;> first | exact hz | exact tail.2⟩

theorem smallSpec (q : Hash) (s : MachineState) (hdr : Word) (base degree nonce : ℕ) :
    Small (spec q s hdr base degree nonce).2 :=
  (smallWalk q hdr base degree 7 (Signer.MenuChain.initial q s hdr base nonce) (smallUnpack _)).2

theorem markBound (s : MachineState) (z : Word) (h : Small (load s (z+24))) :
    (OwnerCodec.bytes (Reveal.Opening.record s z)).toNat < 2^121 * 131 := by
  simp only [Small,load,BitVec.add_assoc] at h
  exact h

#print axioms address
#print axioms quarterAddr
#print axioms halfAddr
#print axioms cell
#print axioms span
#print axioms inside
#print axioms offset
#print axioms apart
#print axioms bound
#print axioms consume
#print axioms decrease
#print axioms smallUnpack
#print axioms smallWalk
#print axioms smallSpec
#print axioms markBound
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
