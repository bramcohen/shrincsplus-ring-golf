import SignLogA5LinkCommit2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open Signer.OwnerTip (small)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

def Keyed (s : MachineState) (items : Fin 128 → List Word) :=
  ∀ i, ∀ x ∈ items i, Stores.Owner.LogRows.rootTag (s.getMem x) = i

def Directory (A c : ℕ → ℕ) (s t : MachineState) :=
  ∀ j, j = 2 ∨ j = 3 → ∃ items ends, Buckets s t (cells (headPtr s j)) items ends ∧
    (∀ i, ∀ x ∈ items i, At A c j x) ∧ Keyed s items

theorem initialDirectory (a : InitialPair h s t) (A : ℕ → ℕ) :
    Directory A (fun _ => 0) s t :=
  fun j hj => ⟨_,_,a.buckets j hj,by simp,by simp [Keyed]⟩

theorem At.index (a : At A c j x) (l : Layout h A c s) (child : j = 2 ∨ j = 3) :
    ∃ i < c j, x = Stores.Owner.Lazy.record s j i := by
  obtain ⟨i,lt,eq⟩ := a
  have size : 3 < h.count := by cases h <;> decide
  exact ⟨i,lt,eq.trans (l.address (by omega) (by omega) lt.le).symm⟩

theorem At.levelZero (a : At A c j x) (child : j = 2 ∨ j = 3) : Level A c 0 x :=
  ⟨j,by omega,by omega,a⟩

theorem At.more (a : At A c j x) (le : c j ≤ e j) : At A e j x := by
  obtain ⟨i,lt,eq⟩ := a
  exact ⟨i,lt.trans_le le,eq⟩

theorem chainMove (chain : Chain s x xs q) (first : pointer u x = pointer s x)
    (next : ∀ y ∈ xs, pointer u (y+28) = pointer s (y+28)) : Chain u x xs q := by
  induction chain with
  | nil valid zero => exact .nil valid (first.trans zero)
  | @cons a x d ys valid rd node tail ih =>
    exact .cons valid (first.trans rd) node
      (ih (next x (by simp)) (fun y hy => next y (by simp [hy])))

structure Reads (A c : ℕ → ℕ) (j : ℕ) (base : Word) (s u : MachineState) : Prop where
  low : ∀ x, At A c j x → u.getMem x = s.getMem x
  cellsEq : ∀ i, pointer u (cells base i) = pointer s (cells base i)
  links : ∀ x, At A c j x → pointer u (x+28) = pointer s (x+28)

theorem moveTable (old : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x)
    (left : Reads A c j (headPtr s j) s u) (right : Reads A c j (headPtr s j) t v) :
    Buckets u v (cells (headPtr s j)) items ends :=
  ⟨fun i => chainMove (old.left i) (left.cellsEq i) (fun x hx => left.links x (live i x hx)),
    fun i => chainMove (old.right i) (right.cellsEq i) (fun x hx => right.links x (live i x hx)),
    old.apart⟩

theorem Directory.move (dir : Directory A c s t) (more : ∀ j, c j ≤ e j)
    (head : ∀ j, j = 2 ∨ j = 3 → headPtr u j = headPtr s j)
    (left : ∀ j, j = 2 ∨ j = 3 → Reads A c j (headPtr s j) s u)
    (right : ∀ j, j = 2 ∨ j = 3 → Reads A c j (headPtr s j) t v) :
    Directory A e u v := by
  intro j child
  obtain ⟨items,ends,table,live,keys⟩ := dir j child
  rw [head j child]
  exact ⟨items,ends,moveTable table live (left j child) (right j child),
    fun i x hx => (live i x hx).more (more j),fun i x hx => by
      rw [(left j child).low x (live i x hx)]
      exact keys i x hx⟩

theorem Reads.high (l : Layout h A c s) (child : j = 2 ∨ j = 3)
    (keep : ∀ z : Word, 0x104000 ≤ z.toNat → v.getMem z = t.getMem z) :
    Reads A c j (headPtr s j) t v := by
  have size : 3 < h.count := by cases h <;> decide
  have ptr (z : Word) (hz : 0x104000 ≤ z.toNat) : pointer v z = pointer t z := by
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep _ (by rw [alignToDword_toNat]; omega)]
  constructor
  · rintro _ ⟨i,lt,rfl⟩
    obtain ⟨_,min,_,max⟩ := l.span (j := j) (by omega) (by omega) lt
    apply keep
    rw [small (by omega)]
    exact min
  · intro i
    obtain ⟨low,high,_⟩ := (l.inv.cells j (by omega) (by omega)).head_range
    apply ptr
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x hx
    have entry := (hx.occupied l (by omega) (by omega)).entry l.inv
    exact ptr _ (Stores.Owner.LogRows.record_link entry).1

theorem Directory.high (dir : Directory A c s t) (l : Layout h A c s)
    (head : ∀ j, j = 2 ∨ j = 3 → headPtr u j = headPtr s j)
    (left : ∀ z : Word, 0x104000 ≤ z.toNat → u.getMem z = s.getMem z)
    (right : ∀ z : Word, 0x104000 ≤ z.toNat → v.getMem z = t.getMem z) :
    Directory A c u v :=
  dir.move (fun _ => le_rfl) head (fun _ hj => .high l hj left) (fun _ hj => .high l hj right)
end

section
open Stores.Owner.Heap (beginAt endAt limitAt)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

def UsedRegion (s : MachineState) (k : ℕ) (z : Word) :=
  (beginAt s k ≤ z.toNat ∧ z.toNat < endAt s k) ∨
  (limitAt s k ≤ z.toNat ∧ z.toNat < limitAt s k+512)

theorem Reads.region (layout : Layout h A c s) (child : k = 2 ∨ k = 3)
    (keep : ∀ z, UsedRegion s k z → u.getMem z = s.getMem z) :
    Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have f := layout.inv.cells k (by omega) (by omega)
  constructor
  · intro x hx
    obtain ⟨i,lt,rfl⟩ := hx.index layout child
    have addr := (f.records le_rfl).addr lt.le
    have := f.count
    apply keep
    left
    unfold beginAt at *
    omega
  · intro i
    obtain ⟨low,high,al⟩ := f.head_range
    have pos : (headPtr s k).toNat = limitAt s k := rfl
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep]
    right
    rw [alignToDword_toNat,cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x hx
    obtain ⟨i,lt,rfl⟩ := hx.index layout child
    have addr := (f.records le_rfl).addr lt.le
    have := f.align
    have := f.size
    have := f.high
    have := f.count
    have off : (28 : Word).toNat = 28 := rfl
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep]
    left
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega

theorem UsedRegion.range {z : Word} (hz : UsedRegion s k z) (l : Layout h A c s)
    (child : k = 2 ∨ k = 3) :
    0x104000 ≤ z.toNat ∧ A k ≤ z.toNat ∧ z.toNat < limitAt s k+512 := by
  have size : 3 < h.count := by cases h <;> decide
  have f := l.inv.cells k (by omega) (by omega)
  have := f.count
  have := f.low
  have := f.size
  have := l.start k (by omega) (by omega)
  unfold UsedRegion at hz
  omega

theorem UsedRegion.below {z : Word} (hz : UsedRegion s k z) (l : Layout h A c s)
    (space : Spacing h s) (child : k = 2 ∨ k = 3) (lt : k < j) (hi : j < 2*h.count) :
    z.toNat < A j := by
  have sep := space.ordered k j (by omega) lt hi
  have := space.indexed k child
  have := l.start j (by omega) hi
  have := hz.range l child
  omega

theorem Pending.reads {a : BitVec 256} (d : Pending h A c j s u a)
    (space : Spacing h s) (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  have f := d.layout.inv.cells j (by omega) (by omega)
  have eq := f.count
  rw [d.layout.start j (by omega) (by omega)] at eq
  have := f.room d.room
  apply Reads.region d.layout child
  intro z hz
  have range := hz.range d.layout child
  apply d.keep _ (by omega)
  rcases lt_trichotomy k j with lt|same|gt
  · have := hz.below d.layout space child lt (by omega)
    omega
  · subst k
    unfold UsedRegion at hz
    omega
  · have := d.layout.ordered space (by omega) gt (by omega)
    omega

theorem WriteAt.reads {a : BitVec 256} {m : ℕ} {tw : Option ℕ}
    (d : WriteAt h A c j s u a m tw) (space : Spacing h s) (deep : 4 ≤ j)
    (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  apply Reads.region d.layout child
  intro z hz
  have := d.hi
  have := hz.range d.layout child
  have := hz.below d.layout space child (j := j) (by omega) (by omega)
  exact d.keep _ (.inr (by omega)) (by omega) (by intros; omega)

theorem AtTip.reads {oracle : Hash} (atTip : AtTip h c s j) (layout : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (out : Signer.OwnerMenu.Result oracle s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (child : k = 2 ∨ k = 3) : Reads A c k (headPtr s k) s u := by
  have size : 3 < h.count := by cases h <;> decide
  have e := (atTip.entry layout leaf hi).1
  have frame : Stores.Owner.Heap.baseAt j < 0x103000 := by
    have := width h
    unfold Stores.Owner.Heap.baseAt
    omega
  apply Reads.region layout child
  intro z hz
  have := hz.range layout child
  have := hz.below layout atTip.space child (by omega) hi
  refine out.frame _ (e.outside _ (by omega)) (by omega) (.inl (by omega)) ?_
  intro x found
  have := Signer.OwnerTip.search_found found
  omega
end

section
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (headPtr)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.Heap (baseAt menu_update)
variable {L M : Finset (Slot h)} {a : BitVec 256} {b d : MachineState}

theorem Descriptors.head (f : Descriptors h p s t) (child : j = 2 ∨ j = 3) :
    headPtr t j = headPtr s j := by
  have size : 3 < h.count := by cases h <;> decide
  exact BitVec.eq_of_toNat_eq (f.limits _ (by omega) (by omega))

theorem Directory.advance (dir : Directory A c s t) (f : Descriptors h p s t)
    (more : ∀ k, c k ≤ e k) (left : Transfer h s u)
    (one : ∀ k, k = 2 ∨ k = 3 → Reads A c k (headPtr s k) s u)
    (two : ∀ k, k = 2 ∨ k = 3 → Reads A c k (headPtr t k) t v) :
    Directory A e u v := by
  have size : 3 < h.count := by cases h <;> decide
  refine dir.move more (fun j child =>
    BitVec.eq_of_toNat_eq (left.limit (i := j) (by omega) (by omega))) one ?_
  intro k child
  rw [← f.head child]
  exact two k child

theorem Directory.pending (dir : Directory A c b d) (f : Descriptors h p b d)
    (st : Staged h A c L p j b d s t a) (left : Spacing h b) (right : Spacing h d) :
    Directory A c s t :=
  dir.advance f (fun _ => le_rfl) st.left.transfer (fun _ hj => st.left.reads left hj)
    (fun _ hj => st.right.reads right hj)

theorem Directory.deep (dir : Directory A c s t) (f : Descriptors h p s t)
    (left : Spacing h s) (right : Spacing h t) (deep : 4 ≤ j)
    (l : Returned h A c s u j n k) (r : Returned h A c t v j n k) :
    Directory A (bump c j 1) u v := by
  obtain ⟨_,_,_,one⟩ := l.write
  obtain ⟨_,_,_,two⟩ := r.write
  exact dir.advance f (by intro i; unfold bump; split <;> omega)
    (Transfer.update h l.update one.stable l.tree)
    (fun _ hj => one.reads left deep hj) (fun _ hj => two.reads right deep hj)

theorem Directory.tip (dir : Directory A c s t) (f : Descriptors h p s t)
    (book : Book A c L s t) (la : OfferAt p s)
    {oracle : Hash} {len : ℕ} (walk : OwnerWalk oracle p s t u v len)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (l : AtTip h c s j) (r : AtTip h c t j)
    (out : Append.Extended oracle M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Directory A (bump c j 1) u v := by
  have := width h
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have up := menu_update (j := j) (by omega) (l.entry book.left leaf hi).1 one
  have packet := one.position.trans (BitVec.eq_of_toNat_eq (la.pos.trans f.left.tree.symm))
  exact dir.advance f (by intro i; unfold bump; split <;> omega)
    (Transfer.update h up walk.left packet) (fun _ hj => l.reads book.left leaf hi one hj)
    (fun _ hj => r.reads book.right leaf hi two hj)

theorem Directory.scan (dir : Directory A c s t) (layout : Layout h A c s)
    (hi : j < 128) (l : Stores.Owner.Lazy.Change (Deep.linked h s) u j) (r : Stores.Owner.Lazy.Change (Deep.linked h t) v j) :
    Directory A c u v := by
  have size : 3 < h.count := by cases h <;> decide
  exact dir.high layout (fun k child =>
    BitVec.eq_of_toNat_eq ((Transfer.scan hi l).limit (i := k) (by omega) (by omega)))
    (fun z hz => l.outside hi z (by omega)) (fun z hz => r.outside hi z (by omega))

theorem Directory.off (dir : Directory A c s t) (layout : Layout h A c s)
    (l : OffCursor s u) (r : OffCursor t v) : Directory A c u v :=
  dir.high layout (fun k child => l.field (by omega) 8 (.inl rfl))
    (fun z hz => l z (by rintro rfl; exact absurd hz (by decide)))
    (fun z hz => r z (by rintro rfl; exact absurd hz (by decide)))
end

section
open Stores.Owner.Heap (Inventory bump)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (Appended appending committed committed_update)
open Alias29.U2752.LogHeads.Append (loaded)
variable {tag : Fin 128}

theorem Directory.insert (dir : Directory A c s t) (space : Spacing h s)
    (lay : Layout h A c s) (child : j = 2 ∨ j = 3) (entry : AtAppend h c s j tag)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x) (keys : Keyed s items)
    (fresh : Stores.Owner.LogRows.rootTag (s.getMem (s.getReg .x8)) = tag)
    (preserve : ∀ k, k = 2 ∨ k = 3 → ∀ x, At A (bump c j 1) k x → u.getMem x = s.getMem x)
    (help : HeapOnly s u)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending h s)) (Alias29.U2752.LogHeads.Append.loaded (appending h t)) u v (ends tag) (items tag))
    (changed : Buckets u v (cells (headPtr s j))
      (fun i => if i = tag then items tag ++ [s.getReg .x8] else items i)
      (fun i => if i = tag then s.getReg .x8+28 else ends i)) :
    Directory A (bump c j 1) u v := by
  intro k other
  have size : 3 < h.count := by cases h <;> decide
  have head : headPtr u k = headPtr s k := help.update.field (show k < 128 by omega) 8 (.inl rfl)
  have more (m : ℕ) : c m ≤ bump c j 1 m := by unfold bump; split <;> omega
  have move (m : ℕ) (row : m = 2 ∨ m = 3) (i : Fin 128) (x : Word)
      (live : At A (bump c j 1) m x)
      (key : Stores.Owner.LogRows.rootTag (s.getMem x) = i) :
      At A (bump c j 1) m x ∧ Stores.Owner.LogRows.rootTag (u.getMem x) = i :=
    ⟨live,by rw [preserve m row x live,key]⟩
  rw [head]
  by_cases ne : k = j
  · subst k
    refine ⟨_,_,changed,?_⟩
    suffices good : ∀ i, ∀ x ∈ (if i = tag then items tag ++ [s.getReg .x8] else items i),
        At A (bump c j 1) j x ∧ Stores.Owner.LogRows.rootTag (u.getMem x) = i from
      ⟨fun i x hx => (good i x hx).1,fun i x hx => (good i x hx).2⟩
    intro i x hx
    by_cases eq : i = tag
    · subst i
      rw [if_pos rfl,List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact move j child tag x ((live tag x old).more (more j)) (keys tag x old)
      · refine move j child tag _ ⟨c j,by unfold bump; simp,?_⟩ fresh
        rw [entry.addr]
        exact lay.address (by omega) (by omega) le_rfl
    · rw [if_neg eq] at hx
      exact move j child i x ((live i x hx).more (more j)) (keys i x hx)
  · obtain ⟨lists,last,b,used,oldKeys⟩ := dir k other
    have keep := space.opposite lay.inv child other (Ne.symm ne) (table.left tag) (table.right tag)
      (fun x hx => (live tag x hx).index lay child) b
      (fun i x hx => (used i x hx).index lay other) out
    exact ⟨_,_,keep,fun i x hx => (used i x hx).more (more k),
      fun i x hx => (move k other i x ((used i x hx).more (more k)) (oldKeys i x hx)).2⟩

theorem saveAway (a : AtSave h s j n) (hi : j < 128) (z : Word) (hz : 0x104000 ≤ z.toNat) :
    (committed h s).getMem z = s.getMem z := by
  have loc := Stores.Owner.Lazy.frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : (alignToDword (s.getReg .x4+4)).toNat < 0x103000 := by
    rw [a.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  change (s.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).getMem z = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne (by rintro rfl; omega)]

theorem Directory.afterSave (dir : Directory A (bump c j 1) u v)
    (child : j = 2 ∨ j = 3) (inv : Inventory h u c)
    (l : AtSave h u j (c j)) (r : AtSave h v j (c j))
    (layout : Layout h A (bump c j 1) (committed h u)) :
    Directory A (bump c j 1) (committed h u) (committed h v) := by
  intro k other
  have size : 3 < h.count := by cases h <;> decide
  have bound : j < 128 := by omega
  have f := committed_update (inv.cells j (by omega) (by omega)) bound l.node l.addr l.room
  have head : headPtr (committed h u) k = headPtr u k :=
    f.field (show k < 128 by omega) 8 (.inl rfl)
  obtain ⟨lists,last,table,live,keys⟩ := dir k other
  rw [← head] at table
  exact ⟨_,_,moveTable table live (.high layout other (saveAway l bound))
    (.high layout other (saveAway r bound)),live,fun i x hx => by
      rw [(Reads.high layout other (saveAway l bound)).low x (live i x hx)]
      exact keys i x hx⟩
end

section
open Cache (Slot)
open Signer.OwnerTip (w)
open Attached.Route (height)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

theorem Directory.reach (dir : Directory A c l r) (a : Evidence A c L l r ys)
    (path : Reach x h c q l r ys s t xs) : Directory A c s t := by
  induction path with
  | start => exact dir
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have old := a.reach before
    have now := old.toSound.off f g scan.frames
    have size : 3 < h.count := by cases h <;> decide
    exact (ih.off old.book.left f g).high now.book.left
      (fun k child => BitVec.eq_of_toNat_eq
        ((Transfer.callback left gl).limit (i := k) (by omega) (by omega)))
      (fun z hz => callbackHeap left z (by omega))
      (fun z hz => callbackHeap right z (by omega))

theorem Directory.empty {i j : MachineState} (dir : Directory A c s t)
    (lay : Layout h A c s) (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Directory A c i j :=
  let ⟨⟨f,g⟩,fi,gj⟩ := emptyOff st scan moved
  (dir.off lay f g).off (lay.off f scan.frames.left) fi gj

theorem bucketDirectory {P : MachineState → Prop} {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r) (dir : Directory A c l r)
    (post : OnHit P x h c q a b l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j → Directory A c i j →
      pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketContext f launch init eq room held st live ctx post
  intro s t u v i j path now scan moved keep sound next
  exact empty path now scan moved keep sound next
    ((dir.reach live path).empty (live.reach path).book.left now scan moved)
end

#print axioms bucketDirectory
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
