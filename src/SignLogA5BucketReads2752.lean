import SignLogA5LiveScan2752
import SignCachedParent
import SignLogOwnerRootTag2752
import SignLogA5BucketLoop2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Signer.OwnerTip (w small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

variable {K : Fin 4} {r : ℕ} {p : Paid}

def Fit (s : MachineState) (x : Word) :=
  HT3.value (s.getMem x) (s.getMem (x+8)) < 131 * 2^120

def Values (h : Height) (A c : ℕ → ℕ) (s : MachineState) :=
  ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, Fit s (w (A j+32*i))

theorem valuesEmpty (h : Height) (A : ℕ → ℕ) (s : MachineState) :
    Values h A (fun _ => 0) s :=
  fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)

private theorem next8 (b : ℕ) : w b+8 = w (b+8) := by
  unfold w
  rw [BitVec.ofNat_add]
  rfl

theorem Book.values (a : Book A c L s t) (ok : Values h A c s) : Values h A c t := by
  intro j lo hi i lt
  have cell := a.rows j lo hi i lt
  have old := ok j lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  rw [cell.low,cell.high]
  exact old

theorem Values.transport (ok : Values h A c s) (a : Layout h A c s)
    (keep : Unchanged s t) : Values h A c t := by
  intro j lo hi i lt
  obtain ⟨_,min,_,lim⟩ := a.span lo hi lt
  have old := ok j lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  rw [keep _ (by rw [small (by omega)]; omega),keep _ (by rw [small (by omega)]; omega)]
  exact old

theorem Values.grow (ok : Values h A c s) (other : Apart A c h s t j)
    (same : ∀ i < c j, PathWire.words t (w (A j+32*i)) = PathWire.words s (w (A j+32*i)))
    (fresh : Fit t (w (A j+32*c j))) : Values h A (bump c j 1) t := by
  intro k lo hi i lt
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    by_cases old : i < c j
    · have e := same i old
      simp only [PathWire.words,Prod.mk.injEq] at e
      rw [Fit,e.1,e.2]
      exact ok _ lo hi i old
    rw [show i = c j by omega]
    exact fresh
  rw [bump,if_neg eq] at lt
  have keep := other k lo hi eq i lt
  have old := ok k lo hi i lt
  unfold Fit at old ⊢
  rw [next8] at old ⊢
  have x : t.getMem (w (A k+32*i)) = s.getMem (w (A k+32*i)) := keep 0 (by decide)
  have y : t.getMem (w (A k+32*i+8)) = s.getMem (w (A k+32*i+8)) := keep 1 (by decide)
  rw [x,y]
  exact old

theorem Values.tip (ok : Values h A c s) (a : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (ready : AtTip h c s j)
    {q : Hash} (out : Signer.OwnerMenu.Result q s u t h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Values h A (bump c j 1) t := by
  have lo : 1 ≤ j := by omega
  have entry := (ready.entry a leaf hi).1
  refine ok.grow (a.apart ready.space lo hi ready.room entry out) ?_ out.root.value_lt
  intro i lt
  have := entry.apart
  have := entry.room
  have := entry.list_lo
  have keep (k : ℕ) (hk : k = 0 ∨ k = 8) :
      t.getMem (w (A j+32*i+k)) = s.getMem (w (A j+32*i+k)) := by
    have atWord : (w (A j+32*i+k)).toNat = A j+32*i+k := small (by omega)
    refine out.frame _ (entry.outside _ (by omega)) (by omega) (.inl (by omega)) ?_
    intro m hit
    obtain ⟨min,max,stride,_⟩ := Signer.OwnerTip.search_found hit
    omega
  rw [PathWire.words,PathWire.words,next8]
  exact Prod.ext (keep 0 (.inl rfl)) (keep 8 (.inr rfl))
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Cache (Slot addrOf)
open Signer.OwnerTip (w small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Reveal.Opening (Row half quarter)
variable {K : Fin 4} {r : ℕ} {p : Paid}

structure Lane (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) : Prop where
  layout : Layout h A c s
  values : Values h A c s
  child : ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, ∀ e < 2, ∃ x, Target A c L j e x ∧
    (s.getWord32 (w (A j+32*i+4*e+16))).zeroExtend 64 = x
  quarters : ∀ z ∈ L, 20 ≤ z.2.val → ∀ side, ∃ y ∈ L, y.2.val < 20 ∧
    Row.quarter.child s (addrOf z) side = addrOf y
  marks : ∀ z ∈ L, (OwnerCodec.bytes (Reveal.Opening.record s (addrOf z))).toNat < 2^121*131
  nonce : ∀ z ∈ L, z.2.val < 20 → (s.getWord32 (addrOf z+48)).toNat < 5

theorem Book.lanes (a : Book A c L s t) (ok : Values h A c s) : Lane A c L s ∧ Lane A c L t := by
  constructor
  · refine ⟨a.left,ok,?_,?_,fun z hz => (a.cache.live z hz).marks.1,
      fun z hz q => ((a.cache.live z hz).nonce q).2.1⟩
    · intro j lo hi i lt e he
      obtain ⟨x,good,left,_⟩ := (a.rows j lo hi i lt).child a.left lo he
      exact ⟨x,good,left⟩
    · intro z hz half side
      obtain ⟨y,hy,lt,left,_⟩ := (a.cache.live z hz).children half side
      exact ⟨y,hy,lt,left⟩
  · refine ⟨a.right,a.values ok,?_,?_,fun z hz => (a.cache.live z hz).marks.2,
      fun z hz q => ((a.cache.live z hz).nonce q).2.2⟩
    · intro j lo hi i lt e he
      obtain ⟨x,good,_,right⟩ := (a.rows j lo hi i lt).child a.left lo he
      exact ⟨x,good,right⟩
    · intro z hz half side
      obtain ⟨y,hy,lt,_,right⟩ := (a.cache.live z hz).children half side
      exact ⟨y,hy,lt,right⟩

def At (A c : ℕ → ℕ) (j : ℕ) (x : Word) := ∃ i < c j, x = w (A j+32*i)

def Level (A c : ℕ → ℕ) (i : ℕ) (x : Word) :=
  ∃ j, 2^(i+1) ≤ j ∧ j < 2*2^(i+1) ∧ At A c j x

theorem At.occupied (a : At A c j x) (lay : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    PathWire.Occupied h c s x := by
  obtain ⟨i,lt,rfl⟩ := a
  exact ⟨j,i,lo,hi,lt,(lay.address lo hi lt.le).symm⟩

theorem At.pair (a : At A c j x) (lane : Lane A c L s) (lo : 1 ≤ j) (hi : j < h.count) :
    At A c (2*j) (Lower.children s x).1 ∧ At A c (2*j+1) (Lower.children s x).2 := by
  obtain ⟨i,lt,rfl⟩ := a
  obtain ⟨al,_,_,lim⟩ := lane.layout.span lo (by omega) lt
  obtain ⟨l,hl,low⟩ := lane.child j lo (by omega) i lt 0 (by decide)
  obtain ⟨r,hr,high⟩ := lane.child j lo (by omega) i lt 1 (by decide)
  rw [Target,if_pos hi] at hl hr
  let b := A j+32*i
  have align : (w b).toNat%8 = 0 := by rw [small (by unfold b; omega)]; exact al
  have left : TopSeek.word s (w b) 16 = l := by
    rw [TopSeek.word_eq_getWord32 align]
    change (s.getWord32 (w b+w 16)).zeroExtend 64 = _
    unfold w
    rw [← BitVec.ofNat_add]
    exact low
  have right : TopSeek.word s (w b) 20 = r := by
    rw [TopSeek.word_eq_getWord32 align]
    change (s.getWord32 (w b+w 20)).zeroExtend 64 = _
    unfold w
    rw [← BitVec.ofNat_add]
    exact high
  have eq : Lower.children s (w b) = (l,r) := by rw [← left,← right]; rfl
  change At A c (2*j) (Lower.children s (w b)).1 ∧ At A c (2*j+1) (Lower.children s (w b)).2
  rw [eq]
  exact ⟨hl,hr⟩

theorem At.halves (a : At A c j x) (lane : Lane A c L s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (side : Bool) :
    ∃ y ∈ L, 20 ≤ y.2.val ∧ Row.half.child s x side = addrOf y := by
  obtain ⟨i,lt,rfl⟩ := a
  let e := if side then 1 else 0
  obtain ⟨z,target,eq⟩ := lane.child j (by omega) hi i lt e (by unfold e; split <;> decide)
  rw [Target,if_neg (Nat.not_lt.mpr leaf)] at target
  obtain ⟨y,mem,half,rfl⟩ := target
  have addr : Row.half.addr (w (A j+32*i)) side = w (A j+32*i+4*e+16) := by
    unfold Row.addr e w
    cases side <;> simp only [BitVec.ofNat_add] <;> rfl
  exact ⟨y,mem,half,by rw [Row.child,addr]; exact eq⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Cache (Slot)
open Signer.OwnerTip (small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open PathWire (profile owner observed follow)
open OwnerPath (top chosen sibling)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

def Starts (A c : ℕ → ℕ) (s : MachineState) :=
  Level A c 0 (s.getReg .x17) ∧ Level A c 0 (s.getReg .x18)

theorem countTop (p : Paid) : (height p.p).count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1) := by
  unfold height PathWire.owner profile Stores.profileNumber
  by_cases a : p.p.2.1.val < 960 <;> by_cases b : p.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem Level.next (a : Level A c i x) (lane : Lane A c L s) (heightEq : h.count = 2^(n+1))
    (lt : i < n) : Level A c (i+1) (Lower.children s x).1 ∧
      Level A c (i+1) (Lower.children s x).2 := by
  obtain ⟨j,lo,hi,z⟩ := a
  have pos : 0 < (2:ℕ)^(i+1) := Nat.pow_pos (by decide)
  have le : (2:ℕ)^(i+1+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at le
  obtain ⟨l,r⟩ := z.pair lane (by omega) (by omega)
  exact ⟨⟨2*j,by rw [pow_succ]; omega,by rw [pow_succ]; omega,l⟩,
    2*j+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega,r⟩

theorem Lane.follow (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) (le : i ≤ OwnerPath.top (PathWire.owner K)) :
    Level A c i (PathWire.follow K r s i).1 ∧ Level A c i (PathWire.follow K r s i).2 := by
  induction i with
  | zero => exact start
  | succ i ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    simp only [PathWire.follow]
    split
    · exact x.next lane size le
    · exact y.next lane size le

theorem Lane.observed (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r i : ℕ) :
    Level A c (OwnerPath.top (PathWire.owner K)-i) (PathWire.observed K r s i).1 ∧
    Level A c (OwnerPath.top (PathWire.owner K)-i) (PathWire.observed K r s i).2 :=
  lane.follow start size r (Nat.sub_le _ _)

theorem Level.valid (a : Level A c i x) (lane : Lane A c L s) (size : h.count = 2^(n+1))
    (le : i ≤ n) : Stores.OwnerOffer.Entry x ∧ Fit s x := by
  obtain ⟨j,lo,hi,z⟩ := a
  have pos : 0 < (2:ℕ)^(i+1) := Nat.pow_pos (by decide)
  have bound : (2:ℕ)^(i+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(z.occupied lane.layout (by omega) (by omega)).entry lane.layout.inv,?_⟩
  obtain ⟨k,lt,rfl⟩ := z
  exact lane.values j (by omega) (by omega) k lt

theorem Lane.links (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) : PathWire.Linked K r s := by
  intro i _
  obtain ⟨x,y⟩ := lane.observed start size r i
  exact ⟨(x.valid lane size (Nat.sub_le _ _)).1,(y.valid lane size (Nat.sub_le _ _)).1⟩

theorem Lane.small (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    PathWire.Siblings K r (PathWire.observed K r s) s := by
  intro i _
  obtain ⟨x,y⟩ := lane.observed start size r (OwnerPath.top (PathWire.owner K)-i)
  unfold PathWire.ownerNode sibling
  split
  · exact (y.valid lane size (Nat.sub_le _ _)).2
  · exact (x.valid lane size (Nat.sub_le _ _)).2

theorem Lane.tip (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    ∃ j, h.count ≤ j ∧ j < 2*h.count ∧ At A c j (chosen r 0 (PathWire.observed K r s)) := by
  obtain ⟨l,b⟩ := lane.observed start size r 0
  have endLevel : Level A c (OwnerPath.top (PathWire.owner K)) (chosen r 0 (PathWire.observed K r s)) := by
    unfold chosen
    split
    · exact l
    · exact b
  rw [size]
  exact endLevel
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Cache (Slot addrOf)
open Signer.OwnerTip (w small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open PathWire (profile owner observed)
open OwnerPath (top chosen sibling)
open Reveal.Opening (Row half quarter)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

theorem inMenu (z : Slot h) : PathWire.InMenu (addrOf z) := by
  have := Stores.Owner.Heap.width h
  exact PathWire.InMenu.ptr (i := 128*z.1.val+z.2.val) (by omega)

theorem Lane.menu (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    PathWire.MenuLinks (OwnerCodec.tip r (observed K r s) s) ∧
      menuBounds (OwnerCodec.tip r (observed K r s) s) := by
  let w := OwnerCodec.tip r (observed K r s) s
  obtain ⟨j,leaf,hi,pick⟩ := lane.tip start size r
  have halves (side : Bool) :
      ∃ z ∈ L, 20 ≤ z.2.val ∧ Row.half.child w (w.getReg .x17) side = addrOf z :=
    pick.halves lane leaf hi side
  obtain ⟨x,hx,tx,sel⟩ := halves (Row.half.side w)
  have halfAt : half w = addrOf x := sel
  have quarters (side : Bool) :
      ∃ z ∈ L, z.2.val < 20 ∧ Row.quarter.child w (half w) side = addrOf z := by
    rw [halfAt]
    exact lane.quarters x hx tx side
  have links : PathWire.MenuLinks w := by
    constructor
    · intro side
      obtain ⟨z,_,_,eq⟩ := halves side
      rw [eq]
      exact inMenu z
    · intro side
      obtain ⟨z,_,_,eq⟩ := quarters side
      rw [eq]
      exact inMenu z
  refine ⟨links,?_⟩
  change menuBounds w
  obtain ⟨l,hl,_,left⟩ := halves (!(Row.half.side w))
  obtain ⟨b,hb,_,right⟩ := quarters (!(Row.quarter.side w))
  obtain ⟨q,hq,small,chosen⟩ := quarters (Row.quarter.side w)
  have first : Row.half.sibling w (w.getReg .x17) = addrOf l := left
  have second : Row.quarter.sibling w (half w) = addrOf b := right
  have last : quarter w = addrOf q := chosen
  rw [menuBounds,first,second,last]
  exact ⟨lane.marks l hl,lane.marks b hb,lane.nonce q hq small⟩

theorem Lane.reads (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1)) : OfferReads p s := by
  obtain ⟨menu,bounds⟩ := lane.menu start size p.rowIndex
  exact ⟨lane.links start size p.rowIndex,menu,lane.small start size p.rowIndex,bounds⟩

theorem Book.offerReads (a : Book A c L s t) (ok : Values h A c s) (eq : h = height p.p)
    (roots : Roots h c s t) (start : Starts A c s) : OfferReads p s ∧ OfferReads p t := by
  have countEq : h.count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1) := by rw [eq,countTop]
  have right : Starts A c t := by rw [Starts,roots.left,roots.right]; exact start
  obtain ⟨l,r⟩ := a.lanes ok
  exact ⟨l.reads start countEq,r.reads right countEq⟩

theorem startPair (l : At A c 2 (s.getReg .x17)) (r : At A c 3 (s.getReg .x18)) :
    Starts A c s :=
  ⟨⟨2,by decide,by decide,l⟩,3,by decide,by decide,r⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner.Heap (Inventory PairedInventory)
open Cache (Slot)
open Signer.OwnerTip (w small)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap.Seek (HeapKept)
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Attached.Route (height)
open TopSeek (side)
open Reload
variable {h : Height} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {s t u v i j l r : MachineState} {x : Paid} {p q : Word} {xs ys : List Word}

structure Sound (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  book : Book A c L s t
  fit : Values h A c s

theorem Layout.off (a : Layout h A c s) (f : OffCursor s u) (inv : Inventory h u c) :
    Layout h A c u := by
  have := Stores.Owner.Heap.width h
  exact ⟨inv,fun k lo hi =>
    (congrArg BitVec.toNat (f.start k (by omega))).trans (a.start k lo hi)⟩

theorem unchangedOff (f : OffCursor s u) : Unchanged s u := by
  intro z hz
  apply f
  rintro rfl
  exact absurd hz (by decide)

theorem Sound.off (a : Sound A c L s t) (f : OffCursor s u) (g : OffCursor t v)
    (inv : PairedInventory h c u v) : Sound A c L u v :=
  ⟨a.book.transport (a.book.left.off f inv.left) (a.book.right.off g inv.right)
    (unchangedOff f) (unchangedOff g),a.fit.transport a.book.left (unchangedOff f)⟩

theorem Layout.keep (a : Layout h A c s) (f : HeapKept s u) : Layout h A c u := by
  have := Stores.Owner.Heap.width h
  exact ⟨f.inventory a.inv,fun k lo hi =>
    (congrArg BitVec.toNat (f.first (show k < 128 by omega))).trans (a.start k lo hi)⟩

theorem unchangedAnswer (f : answered x h u i) : Unchanged u (reload h i) := by
  unfold answered at f
  intro z hz
  rcases hz with ⟨lo,hi⟩ | high
  · refine f.frame z ⟨by unfold Stores.OwnerOffer.Outside; omega,by omega,by omega,?_⟩ ?_ <;>
      rintro rfl <;> exact absurd lo (by decide)
  · exact callbackHeap f z (by omega)

theorem Sound.callback (a : Sound A c L u v) (f : answered x h u i) (g : answered x h v j) :
    Sound A c L (reload h i) (reload h j) := by
  have one : HeapKept u (reload h i) := callbackHeap f
  have two : HeapKept v (reload h j) := callbackHeap g
  exact ⟨a.book.transport (a.book.left.keep one) (a.book.right.keep two)
    (unchangedAnswer f) (unchangedAnswer g),a.fit.transport a.book.left (unchangedAnswer f)⟩

open Stores.Owner.LogRows (rootTag)

theorem Level.low (a : Level A c 0 p) (lay : Layout h A c s) : 0x104000 ≤ p.toNat := by
  obtain ⟨k,lo,hi,i,lt,rfl⟩ := a
  have size : 3 < h.count := by cases h <;> decide
  change 2 ≤ k at lo
  change k < 4 at hi
  obtain ⟨_,min,_,max⟩ := lay.span (j := k) (by omega) (by omega) lt
  rw [small (by omega)]
  exact min

def RootOrder (A c : ℕ → ℕ) (bit a b : Word) :=
  At A c 2 (if bit = 0 then a else b) ∧ At A c 3 (if bit = 0 then b else a)

structure Evidence (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState)
    (xs : List Word) : Prop extends Sound A c L s t where
  supplier : Level A c 0 (s.getReg .x20)
  live : ∀ z ∈ xs, Level A c 0 z
  order : ∀ z ∈ xs, RootOrder A c (s.getReg .x14) (s.getReg .x20) z
  keys : ∀ z ∈ xs, rootTag (s.getMem z) = rootTag (s.getMem (s.getReg .x20))

theorem Evidence.reach (a : Evidence A c L l r ys) (path : Reach x h c q l r ys s t xs) :
    Evidence A c L s t xs := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨step,_,src,nextState⟩ := st.nextWithStep scan left right gl gr
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    refine ⟨(ih.toSound.off f g scan.frames).callback left right,?_,fun z hz =>
      ih.live z (by simp [hz]),?_,?_⟩
    · rw [src]
      exact ih.supplier
    · intro z hz
      rw [nextState.left.bit,step,← st.left.bit,src]
      exact ih.order z (by simp [hz])
    · intro z hz
      have mem := ih.live z (by simp [hz])
      have keep (x : Word) (hx : Level A c 0 x) :=
        (unchangedAnswer left x (.inr (by have := hx.low ih.book.left; omega))).trans
          (unchangedOff f x (.inr (by have := hx.low ih.book.left; omega)))
      rw [src,keep z mem,keep _ ih.supplier]
      exact ih.keys z (by simp [hz])

theorem Evidence.hit (a : Evidence A c L s t (p::xs)) (eq : h = height x.p)
    (st : BucketState h c s t (p::xs) q) (scan : RootScan x.h x.p h c s t u v (p::xs) q) :
    OfferReads x (atOffer h u) ∧ OfferReads x (atOffer h v) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have b := a.toSound.off f g scan.frames
  have pass := st.right.row.paid.trans st.left.row.paid.symm
  have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
  obtain ⟨_,roots,_,_⟩ := scan.offer st.left.caller st.right.caller st.drawn pass bit
    st.source st.twins
  have book : Book A c L (atOffer h u) (atOffer h v) := b.book.same rfl rfl
  have fit : Values h A c (atOffer h u) := b.fit.transport b.book.left (fun _ _ => rfl)
  apply book.offerReads fit eq roots
  have draw : u.getReg .x20 = s.getReg .x20 := scan.out.left.regs .x20 (by unfold scratch; decide)
  obtain ⟨first,_,_,_⟩ := scan.out.next p xs rfl
  have seen := a.supplier
  have found := a.live p (by simp)
  constructor
  · change Level A c 0 (orderedLeft u)
    rw [orderedLeft,first,BitVec.add_sub_cancel,draw]
    split <;> assumption
  · change Level A c 0 (orderedRight u)
    rw [orderedRight,first,BitVec.add_sub_cancel,draw]
    split <;> assumption

theorem emptyOff (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q) (moved : Moved h c u v i j) :
    (OffCursor s u ∧ OffCursor t v) ∧ OffCursor u i ∧ OffCursor v j :=
  ⟨scan.out.off st.left.caller.scan.root,
    (advanced (scan.roots st).1 moved.left).1,
    (advanced (scan.roots st).2 moved.right).1⟩

theorem Evidence.empty (a : Evidence A c L s t []) (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q) (moved : Moved h c u v i j) :
    Sound A c L i j :=
  let ⟨⟨f,g⟩,fi,gj⟩ := emptyOff st scan moved
  (a.toSound.off f g scan.frames).off fi gj moved.inv

def OnHit (P : MachineState → Prop) (x : Paid) (h : Height) (c : ℕ → ℕ) (q : Word)
    (a b l r : MachineState) (ys : List Word) : Prop :=
  ∀ {s t u v i p xs}, Reach x h c q l r ys s t (p::xs) →
    BucketState h c s t (p::xs) q → RootScan x.h x.p h c s t u v (p::xs) q →
    Held a b (atOffer h u) (atOffer h v) → answered x h u i →
    i.getReg .x10 = 1 → OfferReads x (atOffer h u) → Issue.Opening.Typed i → P i

theorem bucketReads {P : MachineState → Prop} {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (post : OnHit P x h c q a b l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j →
      pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  refine bucketLoop f launch init (by rw [eq,x.rootTree_eq]) ⟨?_,?_⟩ room held st
  · intro s t u v i j p xs path now scan keep done _ hit _
    have reads := (live.reach path).hit eq now scan
    exact ⟨reads,post path now scan keep done hit reads.1⟩
  · intro s t u v i j path now scan moved keep
    exact empty path now scan moved keep ((live.reach path).empty now scan moved)
end

#print axioms bucketReads
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
