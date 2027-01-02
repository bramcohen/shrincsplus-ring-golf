import SignLogA5FirstRow2752
import SignRouteMemory
import ReaderOwnerAppend2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory PairedInventory beginAt limitAt)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

structure Layout (h : Height) (A c : ℕ → ℕ) (s : MachineState) : Prop where
  inv : Inventory h s c
  start : ∀ j, 1 ≤ j → j < 2*h.count → beginAt s j = A j

def Target (A c : ℕ → ℕ) (L : Finset (Slot h)) (j e : ℕ) (x : Word) :=
  if j < h.count then ∃ i < c (2*j+e), x = w (A (2*j+e)+32*i)
  else ∃ y ∈ L, 20 ≤ y.2.val ∧ x = addrOf y

structure Cell (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) (j b : ℕ) : Prop where
  low : t.getMem (w b) = s.getMem (w b)
  high : t.getMem (w (b+8)) = s.getMem (w (b+8))
  label : read t (b+24) = read s (b+24)
  flag : read t (b+28) = read s (b+28)
  links : ∀ e < 2, ∃ x, Target A c L j e x ∧
    s.getWord32 (w (b+4*e+16)) = x.truncate 32 ∧ t.getWord32 (w (b+4*e+16)) = x.truncate 32

def Rows (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) :=
  ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, Cell A c L s t j (A j+32*i)

structure Book (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  left : Layout h A c s
  right : Layout h A c t
  cache : Paired L s t
  rows : Rows A c L s t

theorem empty (inv : PairedInventory h (fun _ => 0) s t) (cache : Paired (d := h) ∅ s t) :
    Book (beginAt s) (fun _ => 0) (∅ : Finset (Slot h)) s t :=
  ⟨⟨inv.left,fun _ _ _ => rfl⟩,⟨inv.right,fun j lo hi =>
    congrArg BitVec.toNat (inv.starts j lo hi)⟩,cache,fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem Layout.address (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) (le : i ≤ c j) :
    Stores.Owner.Lazy.record s j i = w (A j+32*i) := by
  have b := a.inv.cells j lo hi
  have size := b.size.trans b.high
  have := b.count
  apply BitVec.eq_of_toNat_eq
  rw [← a.start j lo hi,(b.records le_rfl).addr le,small (by omega)]
  rfl

theorem Layout.span (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) (lt : i < c j) :
    (A j+32*i)%8 = 0 ∧ 0x104000 ≤ A j+32*i ∧ A j+32*i+32 ≤ limitAt s j ∧
      A j+32*i+32 ≤ 0x800000 := by
  have b := a.inv.cells j lo hi
  have := b.low
  have := b.align
  have := b.count
  have := b.size
  have := b.high
  rw [← a.start j lo hi]
  omega

theorem Target.small (z : Target A c L j e x) (a : Layout h A c s)
    (lo : 1 ≤ j) (he : e < 2) : x.toNat < 2^32 := by
  unfold Target at z
  split at z
  next up =>
    obtain ⟨i,lt,rfl⟩ := z
    have := a.span (j := 2*j+e) (by omega) (by omega) lt
    rw [Signer.OwnerTip.small (by omega)]
    omega
  next =>
    obtain ⟨y,_,_,rfl⟩ := z
    have := Cache.span y
    omega

theorem Cell.child (row : Cell A c L s t j b) (a : Layout h A c s) (lo : 1 ≤ j)
    (he : e < 2) : ∃ x, Target A c L j e x ∧
      (s.getWord32 (w (b+4*e+16))).zeroExtend 64 = x ∧
      (t.getWord32 (w (b+4*e+16))).zeroExtend 64 = x := by
  obtain ⟨x,ok,l,r⟩ := row.links e he
  have round : (x.truncate 32).zeroExtend 64 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (ok.small a lo he)]
  exact ⟨x,ok,by rw [l,round],by rw [r,round]⟩

theorem Cell.tip (row : Cell A c L s t j b) (leaf : h.count ≤ j) : Append.Row L s t b := by
  refine ⟨row.low,row.high,row.label,row.flag,?_⟩
  intro e he
  obtain ⟨x,ok,l,r⟩ := row.links e he
  rw [Target,if_neg (Nat.not_lt.mpr leaf)] at ok
  obtain ⟨y,live,half,rfl⟩ := ok
  exact ⟨y,live,half,l,r⟩

theorem Book.tip (a : Book A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    Append.Rows L s t (A j) (c j) :=
  fun i lt => (a.rows j (by omega) hi i lt).tip leaf
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory Drawn)
open Cache (Slot)
open Signer.OwnerTip (w small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

private theorem addAt (b n : ℕ) : w b + w n = w (b+n) := by
  unfold w
  rw [BitVec.ofNat_add]

theorem Cell.packed (row : Cell A c L s t j b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    t.getMem (w b+16) = s.getMem (w b+16) := by
  have at16 : (w b+16).toNat = b+16 := by
    change (w b+w 16).toNat = _
    rw [addAt,small (by omega)]
  obtain ⟨_,_,l,r⟩ := row.links 0 (by decide)
  obtain ⟨_,_,l',r'⟩ := row.links 1 (by decide)
  apply Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.mem_of_halves
  · unfold Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.InMemory
    rw [at16]
    omega
  · rw [at16]
    exact congrArg BitVec.toNat (r.trans l.symm)
  · rw [at16,show b+16+4 = b+4*1+16 by omega]
    exact congrArg BitVec.toNat (r'.trans l'.symm)

theorem Book.frames (a : Book A c L s t) : PairedInventory h c s t := by
  refine ⟨a.left.inv,a.right.inv,?_,?_,?_⟩
  · intro j lo hi
    exact BitVec.eq_of_toNat_eq ((a.right.start j lo hi).trans (a.left.start j lo hi).symm)
  · rintro _ ⟨j,i,lo,hi,lt,rfl⟩
    have row := a.rows j lo hi i lt
    rw [a.left.address lo hi lt.le,PathWire.words,PathWire.words]
    change (t.getMem (w (A j+32*i)),t.getMem (w (A j+32*i)+w 8)) =
      (s.getMem (w (A j+32*i)),s.getMem (w (A j+32*i)+w 8))
    rw [addAt,row.low,row.high]
  · rintro _ ⟨j,i,lo,hi,lt,rfl⟩
    obtain ⟨al,_,_,bound⟩ := a.left.span lo hi lt
    rw [a.left.address lo hi lt.le]
    exact (a.rows j lo hi i lt).packed al bound

theorem Book.tag (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count) (lt : i < c j) :
    TopSeek.label t (Stores.Owner.Lazy.record t j i) = TopSeek.label s (Stores.Owner.Lazy.record s j i) := by
  obtain ⟨al,_,_,bound⟩ := a.left.span lo hi lt
  have value := (a.rows j lo hi i lt).label
  have eq : t.getWord32 (w (A j+32*i+24)) = s.getWord32 (w (A j+32*i+24)) :=
    BitVec.eq_of_toNat_eq value
  have align : (w (A j+32*i)).toNat % 8 = 0 := by rw [small (by omega),al]
  rw [a.right.address lo hi lt.le,a.left.address lo hi lt.le,TopSeek.label,TopSeek.label,
    TopSeek.word_eq_getWord32 align,TopSeek.word_eq_getWord32 align,addAt (A j+32*i) 24,eq]

theorem Book.agree (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (k : ℕ) : Deep.Agree s t j n k := by
  intro i lt
  have dr := a.tag (j := Stores.Owner.Lazy.source j n) (i := n/2) (by unfold Stores.Owner.Lazy.source; omega)
    (by unfold Stores.Owner.Lazy.source; omega) (by rw [draw.fromCount]; omega)
  have peer := a.tag (j := Stores.Owner.Lazy.peer j n) (i := k+i) (by unfold Stores.Owner.Lazy.peer; omega)
    (by unfold Stores.Owner.Lazy.peer; omega) (by rw [draw.otherCount]; exact lt)
  unfold Stores.Owner.Lazy.equal Stores.Owner.Lazy.drawn Stores.Owner.Lazy.partner
  rw [dr,peer]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update bump endAt limitAt)
open Cache (Slot Paired)
open Signer.OwnerTip (w read small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

def Keeps (s t : MachineState) (b : ℕ) :=
  ∀ i < 4, t.getMem (w (b+8*i)) = s.getMem (w (b+8*i))

theorem Keeps.read32 (keep : Keeps s t b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (i : ℕ) (le : b ≤ i) (lt : i < b+32) : t.getWord32 (w i) = s.getWord32 (w i) := by
  let k := (i-b)/8
  have eq : alignToDword (w i) = w (b+8*k) := by
    apply BitVec.eq_of_toNat_eq
    unfold k
    rw [alignToDword_toNat,small (by omega),small (by omega)]
    omega
  rw [getWord32_eq,getWord32_eq,eq,keep k (by unfold k; omega)]

theorem Target.move (z : Target A c L j e x) (more : ∀ i, c i ≤ d i) (sub : L ⊆ M) :
    Target A d M j e x := by
  unfold Target at z ⊢
  split
  next yes =>
    rw [if_pos yes] at z
    obtain ⟨i,hi,rfl⟩ := z
    exact ⟨i,lt_of_lt_of_le hi (more _),rfl⟩
  next no =>
    rw [if_neg no] at z
    obtain ⟨y,mem,half,rfl⟩ := z
    exact ⟨y,sub mem,half,rfl⟩

theorem Cell.move (row : Cell A c L s t j b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (more : ∀ i, c i ≤ d i) (sub : L ⊆ M) (l : Keeps s u b) (r : Keeps t v b) :
    Cell A d M u v j b := by
  have x := l.read32 al hi
  have y := r.read32 al hi
  refine ⟨(r 0 (by decide)).trans (row.low.trans (l 0 (by decide)).symm),
    (r 1 (by decide)).trans (row.high.trans (l 1 (by decide)).symm),?_,?_,?_⟩
  · unfold read
    rw [y (b+24) (by omega) (by omega),x (b+24) (by omega) (by omega)]
    exact row.label
  · unfold read
    rw [y (b+28) (by omega) (by omega),x (b+28) (by omega) (by omega)]
    exact row.flag
  · intro e he
    obtain ⟨z,target,one,two⟩ := row.links e he
    exact ⟨z,target.move more sub,(x _ (by omega) (by omega)).trans one,
      (y _ (by omega) (by omega)).trans two⟩

def Apart (A c : ℕ → ℕ) (h : Height) (s t : MachineState) (j : ℕ) :=
  ∀ k, 1 ≤ k → k < 2*h.count → k ≠ j → ∀ i < c k, Keeps s t (A k+32*i)

theorem Layout.grow (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (up : Update s u j 1) : Layout h A (bump c j 1) u :=
  ⟨a.inv.append up lo hi room,fun m l r =>
    (congrArg BitVec.toNat (up.starts (h := h) m l r)).trans (a.start m l r)⟩

theorem Book.grow (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (room' : endAt t j < limitAt t j)
    (l : Update s u j 1) (r : Update t v j 1) (cache : Paired M u v) (sub : L ⊆ M)
    (left : Apart A c h s u j) (right : Apart A c h t v j)
    (fresh : ∀ i < c j+1, Cell A (bump c j 1) M u v j (A j+32*i)) :
    Book A (bump c j 1) M u v := by
  refine ⟨a.left.grow lo hi room l,a.right.grow lo hi room' r,cache,?_⟩
  intro k low high i lt
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    exact fresh i lt
  rw [bump,if_neg eq] at lt
  obtain ⟨al,_,_,lim⟩ := a.left.span low high lt
  exact (a.rows k low high i lt).move al lim (by intro m; unfold bump; split <;> omega) sub
    (left k low high eq i lt) (right k low high eq i lt)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump endAt limitAt)
open Cache (Slot addrOf)
open Signer.OwnerTip (w read small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Stores.Owner.Heap (Active menu_update width)
open Uniform2752.Digest (Place)
variable {q : Hash} {p : Place} {z : MachineState}

theorem Layout.ordered (a : Layout h A c s) (space : Spacing h s)
    (lo : 1 ≤ j) (lt : j < k) (hi : k < 2*h.count) : limitAt s j ≤ A k := by
  have := space.ordered j k lo lt hi
  have y := a.inv.cells j lo (by omega)
  have := y.size
  have := y.count
  rw [← a.start k (by omega) hi]
  omega

theorem Layout.apart (a : Layout h A c s) (space : Spacing h s) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j)
    (entry : Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s z u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Apart A c h s u j := by
  intro k low high ne i lt r hr
  obtain ⟨_,min,lim,max⟩ := a.span low high lt
  have bound := a.inv.cells j lo hi
  have upto := bound.room room
  have cnt := bound.count
  rw [a.start _ lo hi] at cnt
  have own := entry.apart
  have distant : A k+32*i+8*r < A j ∨ limitAt s j ≤ A k+32*i+8*r := by
    rcases lt_or_gt_of_ne ne with lt'|gt'
    · have := a.ordered space low lt' hi
      omega
    · have := a.ordered space lo gt' high
      omega
  have atWord : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  have frame : Stores.Owner.Heap.baseAt j < 0x103000 := by
    have := width h
    unfold Stores.Owner.Heap.baseAt
    omega
  refine out.frame _ (entry.outside _ (by omega)) (by omega) (by omega) ?_
  intro x found
  obtain ⟨a₀,a₁,_⟩ := Alias29.U2752.Signer.OwnerTip.search_found found
  omega

theorem ofTip (leaf : h.count ≤ j) (row : Append.Row L s t b) : Cell A c L s t j b := by
  refine ⟨row.low,row.high,row.label,row.flag,?_⟩
  intro e he
  obtain ⟨y,mem,half,l,r⟩ := row.links e he
  exact ⟨addrOf y,by rw [Target,if_neg (Nat.not_lt.mpr leaf)]; exact ⟨y,mem,half,rfl⟩,l,r⟩

structure AtTip (h : Height) (c : ℕ → ℕ) (s : MachineState) (j : ℕ) : Prop where
  active : Active h s c
  space : Spacing h s
  params : Stores.Menu.Parameters s
  pc : s.pc = h.tip
  ptr : s.getReg .x4 = framePtr j
  room : endAt s j < limitAt s j

theorem AtTip.entry (a : AtTip h c s j) (l : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      Alias29.U2752.Signer.OwnerTip.read s (Stores.Owner.Heap.baseAt j+40) = j-h.count := by
  rw [← l.start j (by omega) hi]
  exact a.active.entry leaf hi a.pc a.ptr a.room a.params

theorem Book.appendTip (a : Book A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (sub : L ⊆ M)
    (out : Append.Extended q M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Book A (bump c j 1) M u v := by
  have := width h
  have lo : 1 ≤ j := by omega
  have l := (left.entry a.left leaf hi).1
  have r := (right.entry a.right leaf hi).1
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact a.grow lo hi left.room right.room (menu_update (j := j) (by omega) l x)
    (menu_update (j := j) (by omega) r y) out.cache sub
    (a.left.apart left.space lo hi left.room l x) (a.right.apart right.space lo hi right.room r y)
    (fun i lt => ofTip leaf (out.rows i lt))

theorem Book.tipRun (a : Book A c L s t) (q : Hash) (data : MenuData h s t)
    (la : OfferAt p s) (lb : OfferAt p t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ u v len M, OwnerWalk q p s t u v len ∧ Book A (bump c j 1) M u v ∧
      Append.BornExtended q p L M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      L ⊆ M ∧ len + Cache.credit M ≤ 264 + 7*c j + Cache.credit L := by
  obtain ⟨l,number⟩ := left.entry a.left leaf hi
  obtain ⟨r,number'⟩ := right.entry a.right leaf hi
  let o : Fin h.count := ⟨j-h.count,by omega⟩
  have same : Alias29.U2752.Signer.OwnerMenu.args t (Stores.Owner.Heap.baseAt j) (A j) (c j) =
      Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j) := by
    rw [Alias29.U2752.Signer.OwnerMenu.args,Alias29.U2752.Signer.OwnerMenu.args,number,number']
  have own : (Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val := by
    have := width h
    unfold Alias29.U2752.Signer.OwnerMenu.args
    rw [number]
    exact small (by omega)
  obtain ⟨u,v,len,M,one,two,out,sub,price⟩ := Append.runBorn (o := o) q data a.cache la lb l r
    same own (a.tip leaf hi) left.active.pass right.active.pass twins
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact ⟨u,v,len,M,⟨(tipPreserves l x).1,(tipPreserves r y).1,⟨len,one,le_rfl⟩,
    len,two,le_rfl⟩,a.appendTip leaf hi left right sub out.toExtended,out,sub,price⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt Drawn)
open Cache (Slot)
open Signer.OwnerTip (small)
variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Uniform2752.Digest (Place)
variable {p : Option ℕ}

def Unchanged (s u : MachineState) :=
  ∀ z : Word, (0x80000 ≤ z.toNat ∧ z.toNat < 0x100000) ∨ 0x103000 ≤ z.toNat → u.getMem z = s.getMem z

theorem Layout.cursor (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (out : Deep.Outcome h s u j n k p) : Layout h A c u := by
  have := Stores.Owner.Heap.width h
  have update := out.change
  refine ⟨a.inv.same lo (by omega) (fun z hz => update.mem z hz),?_⟩
  intro i low high
  have e := update.first (by omega) (i := i) (by omega)
  exact (congrArg BitVec.toNat e).trans (a.start i low high)

theorem Layout.same (a : Layout h A c s) (mem : u.mem = s.mem) : Layout h A c u :=
  ⟨a.inv.kept mem,fun i lo hi => by
    rw [← a.start i lo hi,beginAt,beginAt,TopSeek.first,TopSeek.first,MachineState.getMem,
      MachineState.getMem,mem]⟩

theorem Book.transport (a : Book A c L s t) (l : Layout h A c u) (r : Layout h A c v)
    (one : Unchanged s u) (two : Unchanged t v) : Book A c L u v := by
  have left : Cache.Keep L s u := Cache.Keep.region L (fun z lo hi => one z (.inl ⟨lo,hi⟩))
  have right : Cache.Keep L t v := Cache.Keep.region L (fun z lo hi => two z (.inl ⟨lo,hi⟩))
  refine ⟨l,r,a.cache.move left right,?_⟩
  intro j lo hi i lt
  obtain ⟨al,min,_,lim⟩ := a.left.span lo hi lt
  refine (a.rows j lo hi i lt).move al lim (fun _ => le_rfl) (fun _ hx => hx) ?_ ?_
  · intro k hk
    apply one
    rw [small (by omega)]
    omega
  · intro k hk
    apply two
    rw [small (by omega)]
    omega

theorem Book.same (a : Book A c L s t) (l : u.mem = s.mem) (r : v.mem = t.mem) :
    Book A c L u v :=
  a.transport (a.left.same l) (a.right.same r) (fun z _ => congrFun l z) (fun z _ => congrFun r z)

theorem Book.scan (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < h.count)
    (l : Deep.Outcome h s u j n k p) (r : Deep.Outcome h t v j n k p) :
    Book A c L u v := by
  have := Stores.Owner.Heap.width h
  exact a.transport (a.left.cursor lo hi l) (a.right.cursor lo hi r)
    (fun z hz => l.change.outside (by omega) z (by omega)) (fun z hz => r.change.outside (by omega) z (by omega))

theorem Book.fresh (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Ready h s j n) (r : Deep.Ready h t j n) :
    ∃ u v p, OwnerWalk q dest s t u v (19+Deep.price n 0 p) ∧ Book A c L u v ∧
      Deep.Plan s j n 0 p ∧ Deep.Outcome h s u j n 0 p ∧ Deep.Outcome h t v j n 0 p := by
  obtain ⟨u,v,p,walk,plan,x,y⟩ := Deep.freshPair q dest l r lo (a.agree (by omega) hi draw 0)
  exact ⟨u,v,p,walk,a.scan (by omega) hi x y,plan,x,y⟩

theorem Book.suspended (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Pending h s j n k) (r : Deep.Pending h t j n k) :
    ∃ u v p, OwnerWalk q dest s t u v (Stores.Owner.Lazy.tests j+22+Deep.price n k p) ∧ Book A c L u v ∧
      Deep.Plan s j n k p ∧ Deep.Outcome h s u j n k p ∧ Deep.Outcome h t v j n k p := by
  obtain ⟨u,v,p,walk,plan,x,y⟩ := Deep.pendingPair q dest l r lo (a.agree (by omega) hi draw k)
  exact ⟨u,v,p,walk,a.scan (by omega) hi x y,plan,x,y⟩
end

#print axioms Book.suspended
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
