import SignLogA5Attempts2752
import SignOwnerHitKeep

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Stores.Owner.Heap (PairedInventory width)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.Owner.Lazy (record)
open Stores.Owner.LogRows (record_link)
open Stores.OwnerOffer (Tree)
open Stores.OwnerOffer.Callback (Done)
open PathWire (Occupied words)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {x q : Word}
  {xs : List Word} {l : Tree} {a : BitVec 256}

theorem callbackHeap (done : Done l s t a) : HeapKept s t := by
  intro z hz
  refine done.frame _ ⟨.inr (by omega),.inr (by omega),.inr (by omega),?_⟩ ?_
  all_goals rintro rfl; exact absurd hz (by decide)

theorem keepLink (f : HeapKept s t) (hi : 0x104000 ≤ x.toNat) : pointer t x = pointer s x := by
  have al : 0x101000 ≤ (alignToDword x).toNat := by rw [alignToDword_toNat]; omega
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,f _ al]

theorem keepChain (f : HeapKept s t) (chain : Chain s x xs q) (hi : 0x104000 ≤ x.toNat)
    (used : ∀ p ∈ xs, Stores.OwnerOffer.Entry p) : Chain t x xs q := by
  induction chain with
  | nil valid zero => exact .nil valid ((keepLink f hi).trans zero)
  | @cons x p q ys valid read node tail ih =>
    exact .cons valid ((keepLink f hi).trans read) node
      (ih (record_link (used p (by simp))).1 (fun y hy => used y (by simp [hy])))

theorem keepOccupied (f : HeapKept s t) : Occupied d c t x ↔ Occupied d c s x := by
  have size := (width d).2
  constructor
  · rintro ⟨j,i,lo,hi,lt,addr⟩
    rw [record,f.first (show j < 128 by omega)] at addr
    exact ⟨j,i,lo,hi,lt,addr⟩
  · rintro ⟨j,i,lo,hi,lt,addr⟩
    refine ⟨j,i,lo,hi,lt,?_⟩
    rw [record,f.first (show j < 128 by omega)]
    exact addr

theorem keepInventory (l : HeapKept s u) (r : HeapKept t v)
    (inv : PairedInventory d c s t) : PairedInventory d c u v := by
  have size := (width d).2
  refine ⟨l.inventory inv.left,r.inventory inv.right,?_,?_,?_⟩
  · intro i lo hi
    rw [l.first (show i < 128 by omega),r.first (show i < 128 by omega),inv.starts i lo hi]
  · intro p live
    have old := (keepOccupied l).mp live
    obtain ⟨lo,hi,_⟩ := old.entry inv.left
    have off : (8 : Word).toNat = 8 := rfl
    have bound : 0x101000 ≤ (p+8).toNat := by rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [words,words,l p (by omega),r p (by omega),l _ bound,r _ bound]
    exact inv.live.label _ old
  · intro p live
    have old := (keepOccupied l).mp live
    obtain ⟨lo,hi,_⟩ := old.entry inv.left
    have off : (16 : Word).toNat = 16 := rfl
    have bound : 0x101000 ≤ (p+16).toNat := by rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [l _ bound,r _ bound]
    exact inv.live.child _ old

theorem cursorStore (e : Stores.OwnerOffer.Entry x)
    (store : u.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem) (f : HeapKept u t) :
    TopSeek.word t 0x101040 28 = x+28 ∧
    TopSeek.word t 0x101040 24 = TopSeek.word s 0x101040 24 := by
  let w := (x+28).truncate 32
  have saved (p : Word) (hp : 0x101000 ≤ (alignToDword p).toNat) :
      t.getWord32 p = (s.setWord32 0x10105c w).getWord32 p := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,f _ hp,
      show u.getMem (alignToDword p) = (s.setWord32 0x10105c w).getMem (alignToDword p)
        from congrFun store _]
  constructor
  · rw [TopSeek.word_eq_getWord32 (by decide)]
    change (t.getWord32 0x10105c).zeroExtend 64 = _
    rw [saved _ (by decide),WordMem.getWord32_setWord32_same]
    apply BitVec.eq_of_toNat_eq
    unfold w
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (record_link e).2]
  · rw [TopSeek.word_eq_getWord32 (by decide),TopSeek.word_eq_getWord32 (by decide)]
    change (t.getWord32 0x101058).zeroExtend 64 = (s.getWord32 0x101058).zeroExtend 64
    rw [saved _ (by decide),WordMem.getWord32_setWord32_ne _ _ _ _ (by decide) (by decide) (by decide)]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner.LogRows (record_link OffCursor scanning)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.OwnerOffer (Snapshot regs Outside)
open Stores.OwnerOffer.Callback (Done Resume Away)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected scratch)
open TopSeek (field Span draw other first)
structure RowData (s : MachineState) : Prop where
  paid : s.getReg .x7 = 0
  supplier : Span (draw s) 64
  opposite : Span (other s) 64
  high : 0x101080 ≤ (draw s).toNat
  source : s.getReg .x20 = supply s

structure Restart (d : Height) (s t : MachineState) (x : Word) (xs : List Word) (q : Word) : Prop where
  active : Active d t
  drawEq : draw t = draw s
  step : field t 24 = field s 24
  cursor : field t 28 = x+28
  source : supply t = s.getReg .x20
  chain : Chain t (field t 28) xs q
  ctrl : t.getReg .x3 = 0x100000
  stack : t.getReg .x2 = 0x18d0
  link : t.getMem 0x100000 = (rootTree d).link
  twins : t.getReg .x26 = s.getReg .x26

variable {s t u : MachineState} {d : Height} {x q : Word} {xs : List Word} {a : BitVec 256}

theorem restart (caller : ScanCaller d s) (row : RowData s)
    (run : LogHeads.Scan.Result (scanning d s) u) (off : OffCursor s u)
    (store : u.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem)
    (e : Stores.OwnerOffer.Entry x) (used : ∀ p ∈ xs, Stores.OwnerOffer.Entry p)
    (chain : Chain u (Alias29.U2752.LogHeads.Scan.selected u) xs q) (pos : Alias29.U2752.LogHeads.Scan.selected u = x+28)
    (done : Done (rootTree d) (atOffer d u) t a)
    (go : Resume (rootTree d) (atOffer d u) t) :
    Restart d s t x xs q := by
  have keep : HeapKept u t := callbackHeap done
  have node : t.getReg .x4 = 0x101040 :=
    (congrArg Snapshot.node done.snapshot).trans
      ((run.regs .x4 (by unfold scratch; decide)).trans caller.scan.root)
  have parent : t.getReg .x6 = 0x101040 :=
    (congrArg Snapshot.root done.snapshot).trans
      ((run.regs .x6 (by unfold scratch; decide)).trans caller.parent)
  have pass : (regs (atOffer d u)).pass = 0 :=
    (run.regs .x7 (by unfold scratch; decide)).trans row.paid
  have pc := go.pc
  rw [if_pos pass,show (rootTree d).seek = d.seek by cases d <;> rfl] at pc
  have paid : t.getReg .x7 = 0 := (congrArg Snapshot.pass done.snapshot).trans pass
  obtain ⟨cur,step⟩ := cursorStore e store keep
  have cursor : field t 28 = x+28 := by rw [field,node,cur]
  have same : field t 24 = field s 24 := by rw [field,field,node,caller.scan.root,step]
  have base : field t 16 = field s 16 := by
    rw [field,field,node,caller.scan.root,TopSeek.word,TopSeek.word,
      keep _ (by decide),off _ (by decide)]
  have left : draw t = draw s := by rw [draw,draw,same,base]
  have right : other t = other s := by rw [other,other,same,base]
  have src : supply t = s.getReg .x20 := by
    have high := row.high
    have lo : 0x101000 ≤ (draw s).toNat := by omega
    have ne : draw s ≠ 0x101058 := by
      intro eq
      rw [eq] at high
      exact absurd high (by decide)
    rw [row.source,supply,supply,left,same,TopSeek.first,TopSeek.first,keep _ lo,off _ ne]
  have bound := (record_link e).1
  have nz : field t 28 ≠ 0 := by
    rw [cursor]
    intro eq
    rw [eq] at bound
    exact absurd bound (by decide)
  rw [pos] at chain
  refine ⟨⟨pc,node,parent,paid,nz,left.symm ▸ row.supplier,right.symm ▸ row.opposite⟩,
    left,same,cursor,src,?_,go.ctrl,done.base,?_,?_⟩
  · rw [cursor]
    exact keepChain keep chain bound used
  · exact (done.frame 0x100000 (by unfold Away Outside; decide) (by decide)).trans
      ((off _ (by decide)).trans caller.link)
  · exact (congrArg Snapshot.twins done.snapshot).trans
      (run.regs .x26 (by unfold scratch; decide))

theorem Restart.next (f : Restart d s t x xs q) (e : Stores.OwnerOffer.Entry (s.getReg .x20)) :
    ScanCaller d (reload d t) ∧ Chain (reload d t) (Alias29.U2752.LogHeads.Scan.selected (reload d t)) xs q :=
  f.active.scan (by rw [f.source]; exact e) f.chain f.ctrl f.stack f.link
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.Owner.LogRows (scanning OffCursor)
open Stores.OwnerOffer (Tree count)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected)
open PathWire (Occupied)
open TopSeek (field side)
open Uniform2752.Digest (Place)
structure Lane (d : Height) (s : MachineState) : Prop where
  caller : ScanCaller d s
  row : RowData s
  step : s.getReg .x13 = field s 24
  bit : s.getReg .x14 = side (field s 24)

structure BucketState (d : Height) (c : ℕ → ℕ) (s t : MachineState)
    (xs : List Word) (q : Word) : Prop where
  inv : PairedInventory d c s t
  left : Lane d s
  right : Lane d t
  first : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q
  second : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q
  drawn : Occupied d c s (s.getReg .x20)
  live : ∀ p ∈ xs, Occupied d c s p
  source : t.getReg .x20 = s.getReg .x20
  step : field t 24 = field s 24
  twins : t.getReg .x26 = s.getReg .x26
  more : count s ≠ 0

variable {s t u v i j : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word}
  {p q : Word} {h : Hash} {place : Place} {a b : BitVec 256}

theorem Restart.lane (z : Restart d s i p xs q) (l : Lane d s)
    (e : Stores.OwnerOffer.Entry (s.getReg .x20)) :
    Lane d (reload d i) ∧ Chain (reload d i) (Alias29.U2752.LogHeads.Scan.selected (reload d i)) xs q := by
  obtain ⟨caller,chain⟩ := z.next e
  have high : 0x101080 ≤ (TopSeek.draw i).toNat := by rw [z.drawEq]; exact l.row.high
  exact ⟨⟨caller,⟨z.active.paid,z.active.supplier,z.active.opposite,high,rfl⟩,rfl,rfl⟩,chain⟩

theorem resumedPositive {l : Tree} (done : Done l s i a) (go : Resume l s i) : count i ≠ 0 := by
  have ne : i.pc ≠ l.link := by
    rw [go.pc]; split <;> cases l <;> decide
  cases done.exit with
  | stop _ back => exact False.elim (ne back.1)
  | last _ _ back => exact False.elim (ne back.1)
  | veto _ _ back => exact False.elim (ne back.1)
  | select _ _ back _ => exact False.elim (ne back.1)
  | resume _ more _ => rw [done.debit]; exact more

theorem BucketState.nextWithStep (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    field (reload d i) 24 = field s 24 ∧
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  have root := st.left.caller.scan.root
  have off : OffCursor s u ∧ OffCursor t v := scan.out.off root
  obtain ⟨_,_,lu,rv⟩ := scan.out.next p xs rfl
  have lmem : u.mem = (s.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at lu
    exact lu
  have rmem : v.mem = (t.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at rv
    exact rv
  obtain ⟨lp,rp,lc,rc⟩ := scan.tail p xs rfl
  have entry := (st.live p (by simp)).entry st.inv.left
  have used : ∀ y ∈ xs, Stores.OwnerOffer.Entry y :=
    fun y hy => (st.live y (by simp [hy])).entry st.inv.left
  have first := restart st.left.caller st.left.row scan.out.left off.1 lmem entry used lc lp dl gl
  have second := restart st.right.caller st.right.row scan.out.right off.2 rmem entry used rc rp dr gr
  have supplier := st.drawn.entry st.inv.left
  obtain ⟨l,chain⟩ := first.lane st.left supplier
  obtain ⟨r,other⟩ := second.lane st.right (by rw [st.source]; exact supplier)
  have left : HeapKept u (reload d i) := callbackHeap dl
  have right : HeapKept v (reload d j) := callbackHeap dr
  have src : (reload d i).getReg .x20 = s.getReg .x20 := first.source
  have src' : (reload d j).getReg .x20 = t.getReg .x20 := second.source
  refine ⟨first.step,walk h place first.active second.active,src,keepInventory left right scan.frames,l,r,chain,other,
    ?_,?_,src'.trans (st.source.trans src.symm),second.step.trans (st.step.trans first.step.symm),
    second.twins.trans (st.twins.trans first.twins.symm),resumedPositive dl gl⟩
  · rw [src]
    exact (keepOccupied left).mpr (cursorLive off.1 st.drawn)
  · exact fun x hx => (keepOccupied left).mpr (scan.live x (by simp [hx]))

theorem BucketState.nextWithSource (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  exact (st.nextWithStep scan dl dr gl gr).2

theorem BucketState.next (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  obtain ⟨walk,_,state⟩ := st.nextWithSource scan dl dr gl gr
  exact ⟨walk,state⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner.Heap (PairedInventory)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Scan (scratch)
open TopSeek (field Write incWord)
def answered (x : Paid) (d : Height) (u i : MachineState) :=
  Done (rootTree d) (atOffer d u) i (x.h (query (atOffer d u)))

inductive Reach (x : Paid) (d : Height) (c : ℕ → ℕ) (q : Word)
    (l r : MachineState) (ys : List Word) : MachineState → MachineState → List Word → Prop where
  | start : Reach x d c q l r ys l r ys
  | next {s t u v i j : MachineState} {p : Word} {xs : List Word}
      (before : Reach x d c q l r ys s t (p::xs)) (st : BucketState d c s t (p::xs) q)
      (scan : RootScan x.h x.p d c s t u v (p::xs) q)
      (left : answered x d u i) (right : answered x d v j)
      (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
      Reach x d c q l r ys (reload d i) (reload d j) xs

structure Moved (d : Height) (c : ℕ → ℕ) (u v i j : MachineState) : Prop where
  inv : PairedInventory d c i j
  pc : i.pc = d.seek
  pc' : j.pc = d.seek
  left : Write u i (incWord u)
  right : Write v j (incWord v)
  same : field j 24 = field i 24
  zero : field i 28 = 0
  zero' : field j 28 = 0

structure Continuations (P : MachineState → Prop) (x : Paid) (d : Height) (c : ℕ → ℕ) (q : Word)
    (a b l r : MachineState) (ys : List Word) (B : ℕ) : Prop where
  hit : ∀ {s t u v i j p xs}, Reach x d c q l r ys s t (p::xs) →
    BucketState d c s t (p::xs) q → RootScan x.h x.p d c s t u v (p::xs) q →
    Held a b (atOffer d u) (atOffer d v) → answered x d u i → answered x d v j →
    i.getReg .x10 = 1 → j.getReg .x10 = 1 →
    (OfferReads x (atOffer d u) ∧ OfferReads x (atOffer d v)) ∧ (Issue.Opening.Typed i → P i)
  empty : ∀ {s t u v i j}, Reach x d c q l r ys s t [] →
    BucketState d c s t [] q → RootScan x.h x.p d c s t u v [] q →
    Moved d c u v i j → Held a b i j →
    pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)

variable {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word} {s t u v : MachineState}

theorem RootScan.roots {xs : List Word} (st : BucketState d c s t xs q)
    (scan : RootScan x.h x.p d c s t u v xs q) : u.getReg .x4 = 0x101040 ∧ v.getReg .x4 = 0x101040 :=
  ⟨(scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root,
   (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root⟩

theorem BucketState.empty (st : BucketState d c s t [] q)
    (scan : RootScan x.h x.p d c s t u v [] q) :
    ∃ i j, OwnerWalk x.h x.p u v i j 4 ∧ Moved d c u v i j := by
  have pc : u.pc = d.seek+204 := scan.pc.trans (if_pos rfl)
  obtain ⟨node,node'⟩ := scan.roots st
  have same : v.getReg .x13 = u.getReg .x13 := by
    rw [scan.out.left.regs .x13 (by unfold scratch; decide),
      scan.out.right.regs .x13 (by unfold scratch; decide)]
    exact st.right.step.trans (st.step.trans st.left.step.symm)
  obtain ⟨i,j,walk,inv,a,b,f,g,e,z,w⟩ :=
    emptyWalk x.h x.p scan.frames pc (scan.out.pc.trans pc) node node' same
  exact ⟨i,j,walk,inv,a,b,f,g,e,z,w⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.OwnerOffer (count)
open TopSeek (side)
variable {P : MachineState → Prop} {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word}
  {a b l r e w z y : MachineState} {target B : ℕ} {ys : List Word}

theorem loop (f : Front x e w target y z a b) (launch : Launch x e w)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : Continuations P x d c q a b l r ys B) (room : 84845 ≤ B)
    (s t : MachineState) (xs : List Word) (reach : Reach x d c q l r ys s t xs)
    (held : Held a b s t) (st : BucketState d c s t xs q) :
    pairBudgetFor P x.h x.p s t (B+18+40*slots s+credit s) (B+18+40*slots s+credit t) := by
  induction xs generalizing s t with
  | nil =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    obtain ⟨i,j,step,moved⟩ := st.empty (x := x) scan
    have next := cont.empty reach st scan moved (step.held (scan.walk.held held))
    have same : slots i = slots s := by
      unfold slots
      rw [step.left.quiet.number,scan.walk.left.quiet.number]
    exact (scan.walk.prepend (step.prepend next)).weaken (by omega) (by omega)
  | cons p xs ih =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    have pass := st.right.row.paid.trans st.left.row.paid.symm
    have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
    obtain ⟨step,roots,left,right⟩ := scan.offer st.left.caller st.right.caller st.drawn
      pass bit st.source st.twins
    rw [tree] at left right
    have keep := step.held (scan.walk.held held)
    have num : count (atOffer d u) = count s :=
      step.left.quiet.number.trans scan.walk.left.quiet.number
    have more : count (atOffer d u) ≠ 0 := by rw [num]; exact st.more
    have eq : slots (atOffer d u) = slots s := congrArg BitVec.toNat num
    have pos : 0 < slots s := by
      by_contra bad
      apply st.more
      apply BitVec.eq_of_toNat_eq
      change slots s = 0
      omega
    let L := B+39+40*(slots s-1)
    have enough : 84845 ≤ L := by unfold L; omega
    have offer : pairBudgetFor P x.h x.p (atOffer d u) (atOffer d v)
        (L + credit (atOffer d u)) (L + credit (atOffer d v)) := by
      apply f.offerPair launch init keep roots left right more enough enough
      · intro i j dl dr hit hit'
        rw [← tree] at dl dr
        exact cont.hit reach st scan keep dl dr hit hit'
      · intro i j dl dr gl gr now _ _ dec
        rw [← tree] at dl dr gl gr
        obtain ⟨reloads,newState⟩ := st.next scan dl dr gl gr
        have path := ih (reload d i) (reload d j) (.next reach st scan dl dr gl gr)
          (reloads.held now) newState
        have same : slots (reload d i) = slots i := rfl
        exact (reloads.prepend path).weaken (by unfold L; omega) (by unfold L; omega)
    exact (scan.walk.prepend (step.prepend offer)).weaken (by unfold L; omega) (by unfold L; omega)

theorem bucketLoop (f : Front x e w target y z a b) (launch : Launch x e w)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : Continuations P x d c q a b l r ys B) (room : 84845 ≤ B)
    (held : Held a b l r) (st : BucketState d c l r ys q) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) :=
  loop f launch init tree cont room l r ys .start held st
end

#print axioms bucketLoop
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
