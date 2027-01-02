import SignLogA5MenuChain2752
import SignMenuQuarterLinks
import Alias29TreeMul

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load unpack walk spec absorb)
open Alias29.Images.FieldTree (or57')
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load Done)
open Alias29.U2752.LogCap.OwnerPass (offerFrame)
open Stores.OwnerOffer (Outside)
variable {d : Height} {x y : Slot d} {L M : Finset (Slot d)} {s t u v : MachineState}

def Hot (s : MachineState) (x : Slot d) := s.getMem (addrOf x+56) ≠ 0

def Meta (L : Finset (Slot d)) (x : Slot d) (a b : Word) : Prop :=
  (x.2.val < 20 → extractWord32 b 0 = extractWord32 a 0 ∧ (extractWord32 a 0).toNat < 5) ∧
  (20 ≤ x.2.val → ∀ j : Bool, ∃ y ∈ L, y.2.val < 20 ∧
    (extractWord32 a (if j then 1 else 0)).zeroExtend 64 = addrOf y ∧
    (extractWord32 b (if j then 1 else 0)).zeroExtend 64 = addrOf y)

theorem Meta.mono {a b : Word} (meta : Meta L x a b) (sub : L ⊆ M) : Meta M x a b := by
  refine ⟨meta.1,?_⟩
  intro half j
  obtain ⟨z,hz,rest⟩ := meta.2 half j
  exact ⟨z,sub hz,rest⟩

structure Payload (L : Finset (Slot d)) (x : Slot d) (s t : MachineState) : Prop where
  root : load t (addrOf x) = load s (addrOf x)
  otherSmall : Small (load t (addrOf x+24))
  small : Small (load s (addrOf x+24))
  meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))

structure Paired (L : Finset (Slot d)) (s t : MachineState) : Prop where
  left : ∀ x, Hot s x ↔ x ∈ L
  right : ∀ x, Hot t x ↔ x ∈ L
  live : ∀ x ∈ L, Payload L x s t

theorem empty (l : ∀ o, o < d.count → Stores.Menu.Clear o s)
    (r : ∀ o, o < d.count → Stores.Menu.Clear o t) : Paired (d := d) ∅ s t := by
  have cold {w : MachineState} (h : ∀ o, o < d.count → Stores.Menu.Clear o w) (z : Slot d) :
      ¬ Hot w z := by
    intro hit
    exact hit (h z.1.val z.1.isLt z.2.val (by omega))
  exact ⟨fun z => iff_of_false (cold l z) (by simp),
    fun z => iff_of_false (cold r z) (by simp),fun z hz => by simp at hz⟩

def Unchanged (s t : MachineState) (x : Slot d) :=
  ∀ k : Word, k.toNat < 64 → t.getMem (addrOf x+k) = s.getMem (addrOf x+k)

theorem Unchanged.root (a : Unchanged s t x) : load t (addrOf x) = load s (addrOf x) := by
  have first := a 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [load,load,first,a 8 (by decide),a 16 (by decide)]

theorem Unchanged.mark (a : Unchanged s t x) :
    load t (addrOf x+24) = load s (addrOf x+24) := by
  simp only [load,BitVec.add_assoc]
  rw [a 24 (by decide),a (24+8) (by decide),a (24+16) (by decide)]

theorem Payload.move (p : Payload L x s t) (sub : L ⊆ M)
    (l : Unchanged s u x) (r : Unchanged t v x) : Payload M x u v := by
  refine ⟨r.root.trans (p.root.trans l.root.symm),by rw [r.mark]; exact p.otherSmall,
    by rw [l.mark]; exact p.small,?_⟩
  rw [l 48 (by decide),r 48 (by decide)]
  exact p.meta.mono sub

structure Keep (L : Finset (Slot d)) (s t : MachineState) : Prop where
  flags : ∀ x : Slot d, t.getMem (addrOf x+56) = s.getMem (addrOf x+56)
  body : ∀ x ∈ L, Unchanged s t x

theorem Keep.region (L : Finset (Slot d)) (f : ∀ a : Word, 0x80000 ≤ a.toNat →
    a.toNat < 0x100000 → t.getMem a = s.getMem a) : Keep L s t := by
  have all (z : Slot d) : Unchanged s t z := by
    intro k hk
    have := span z
    apply f <;> rw [offset z k hk] <;> omega
  exact ⟨fun z => all z 56 (by decide),fun z _ => all z⟩

theorem Keep.offer (L : Finset (Slot d)) (f : offerFrame s t) : Keep L s t := by
  apply Keep.region
  intro a lo hi
  refine f a ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
    rintro rfl <;> exact absurd lo (by decide)

theorem Keep.heap (L : Finset (Slot d)) (f : HeapOnly s t) : Keep L s t :=
  Keep.region L (fun q _ hi => f q (.inl (by omega)))

theorem Keep.coldStore (cold : x ∉ L)
    (f : ∀ a, a ≠ addrOf x+48 → t.getMem a = s.getMem a) : Keep L s t := by
  have off (z : Slot d) (ne : z ≠ x) : Unchanged s t z := by
    intro k hk
    apply f
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [offset z k hk,offset x 48 (by decide),show (48 : Word).toNat = 48 by rfl] at h
    have := apart ne
    omega
  refine ⟨?_,fun z hz => off z (by rintro rfl; contradiction)⟩
  intro z
  by_cases ne : z = x
  · subst z
    apply f
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [offset x 56 (by decide),offset x 48 (by decide),
      show (56 : Word).toNat = 56 by rfl,show (48 : Word).toNat = 48 by rfl] at h
    omega
  · exact off z ne 56 (by decide)

theorem Paired.move (p : Paired L s t) (l : Keep L s u) (r : Keep L t v) : Paired L u v :=
  ⟨fun z => by rw [Hot,l.flags]; exact p.left z,fun z => by rw [Hot,r.flags]; exact p.right z,
   fun z hz => (p.live z hz).move (fun _ h => h) (l.body z hz) (r.body z hz)⟩

variable {hdr : Word} {pair : Triple × Triple}

private theorem outside (out : Done s u hdr (addrOf x) pair) (ne : y ≠ x) :
    Unchanged s u y := by
  intro k hk
  have hi := offset y k hk
  have := span y
  have sep := apart ne
  exact out.frame _ (.inr (by omega)) (by omega)

private theorem newFlags (flags : ∀ z, Hot s z ↔ z ∈ L)
    (out : Done s u hdr (addrOf x) pair) (z : Slot d) : Hot u z ↔ z ∈ insert x L := by
  by_cases eq : z = x
  · subst z
    exact iff_of_true (by rw [Hot,out.flag]; decide) (Finset.mem_insert_self _ _)
  · rw [Finset.mem_insert,or_iff_right eq,Hot,outside out eq 56 (by decide)]
    exact flags z

theorem Paired.fillAcross {other : Triple × Triple} (p : Paired L s t) (cold : x ∉ L)
    (l : Done s u hdr (addrOf x) pair) (r : Done t v hdr (addrOf x) other)
    (eq : other.1 = pair.1) (small : Small pair.2) (bound : Small other.2)
    (meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))) :
    Paired (insert x L) u v ∧ credit (insert x L) + 267 = credit L := by
  have sub : L ⊆ insert x L := fun _ h => Finset.mem_insert.mpr (.inr h)
  refine ⟨⟨newFlags p.left l,newFlags p.right r,?_⟩,consume cold⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|used
  · refine ⟨r.root.trans (eq.trans l.root.symm),by rw [r.mark]; exact bound,
      by rw [l.mark]; exact small,?_⟩
    rw [l.links,r.links]
    exact meta.mono sub
  · have ne : z ≠ x := by rintro rfl; contradiction
    exact (p.live z used).move sub (outside l ne) (outside r ne)

theorem Paired.fill (p : Paired L s t) (cold : x ∉ L)
    (l : Done s u hdr (addrOf x) pair) (r : Done t v hdr (addrOf x) pair)
    (small : Small pair.2)
    (meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))) :
    Paired (insert x L) u v ∧ credit (insert x L) + 267 = credit L :=
  p.fillAcross cold l r rfl small small meta
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Reveal.Opening (Row record)
variable {d : Height} {x : Slot d} {L : Finset (Slot d)} {s t : MachineState}

theorem Payload.marks (a : Payload L x s t) :
    (OwnerCodec.bytes (record s (addrOf x))).toNat < 2^121 * 131 ∧
    (OwnerCodec.bytes (record t (addrOf x))).toNat < 2^121 * 131 := by
  exact ⟨markBound _ _ a.small,markBound _ _ a.otherSmall⟩

private theorem word (s : MachineState) (x : Slot d) :
    s.getWord32 (addrOf x+48) = extractWord32 (s.getMem (addrOf x+48)) 0 := by
  have read := quarter_word32 (cell x) s false
  simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at read
  exact read

theorem Payload.nonce (a : Payload L x s t) (q : x.2.val < 20) :
    t.getWord32 (addrOf x+48) = s.getWord32 (addrOf x+48) ∧
    (s.getWord32 (addrOf x+48)).toNat < 5 ∧ (t.getWord32 (addrOf x+48)).toNat < 5 := by
  obtain ⟨eq,lt⟩ := a.meta.1 q
  rw [word,word,eq]
  exact ⟨rfl,lt,lt⟩

theorem Payload.children (a : Payload L x s t) (half : 20 ≤ x.2.val) (j : Bool) :
    ∃ y ∈ L, y.2.val < 20 ∧ Row.quarter.child s (addrOf x) j = addrOf y ∧
      Row.quarter.child t (addrOf x) j = addrOf y := by
  obtain ⟨y,hy,q,left,right⟩ := a.meta.2 half j
  refine ⟨y,hy,q,?_,?_⟩
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell x) s j]
    exact left
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell x) t j]
    exact right

theorem coldStart (l : ColdMenu d s) (r : ColdMenu d t) : Paired (d := d) ∅ s t :=
  empty l.clear r.clear
end

#print axioms coldStart
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
