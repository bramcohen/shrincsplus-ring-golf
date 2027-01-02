import SignLogA5OwnerRank2752
import SignLogOwnerSavedPair2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores (atByte)
open Stores.Owner (Height Nodes extend rowEnd framePtr)
open Stores.Owner.Heap (FitsRows beginAt limitAt)
open Stores.Owner.LogRows (caps fits)
variable {s t : MachineState} {i j k n c : ℕ} {a : Word} {cs : List ℕ} {d : Height}

private theorem untruncated (x : Word) (lt : x.toNat < 2^32) : (extend x).toNat = x.toNat := by
  rw [extend,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt lt]

private theorem rowAddr (upper : a.toNat + i*(72*c) ≤ 0x800000) :
    (rowEnd a c i).toNat = a.toNat + i*(72*c) := by
  rw [rowEnd,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem frameInterval (nodes : Nodes (c::cs) i a s)
    (upper : a.toNat + i*(72*c) ≤ 0x800000) (lt : j < i) :
    beginAt s (i+j) = a.toNat + j*(72*c) ∧
    limitAt s (i+j) = beginAt s (i+j) + 32*c := by
  rw [Nodes] at nodes
  have node := nodes.1 j lt
  have room := Nat.mul_le_mul_right (72*c) lt
  rw [Nat.succ_mul] at room
  have addr := rowAddr (a := a) (i := j) (c := c) (by omega)
  have off : (atByte (32*c)).toNat = 32*c := by
    rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have first : TopSeek.first s (framePtr (i+j)) = extend (rowEnd a c j) := by
    rw [TopSeek.first_eq]
    exact congrArg (BitVec.zeroExtend 64) node.start
  have last : TopSeek.word s (framePtr (i+j)) 8 = extend (rowEnd a c j + atByte (32*c)) :=
    congrArg (BitVec.zeroExtend 64) node.limit
  have stop : (rowEnd a c j + atByte (32*c)).toNat = (rowEnd a c j).toNat + 32*c := by
    rw [BitVec.toNat_add_of_lt (by omega),off]
  rw [beginAt,first,untruncated _ (by omega),limitAt,last,untruncated _ (by omega),stop]
  exact ⟨addr,rfl⟩

def SpacedFrom (s : MachineState) (i n : ℕ) (a : Word) : Prop :=
  ∀ j, i ≤ j → j < 2*n → a.toNat ≤ beginAt s j ∧
    ∀ k, j < k → k < 2*n → 2*limitAt s j ≤ beginAt s j + beginAt s k

theorem rowSpacing (nodes : Nodes cs i a s) (fit : FitsRows cs i a n) :
    SpacedFrom s i n a := by
  induction cs generalizing i a with
  | nil =>
    rw [FitsRows] at fit
    intro j lo hi
    omega
  | cons c cs ih =>
    rw [FitsRows] at fit
    have upper := fit.2.2.1
    have rest : Nodes cs (2*i) (rowEnd a c i) s := by rw [Nodes] at nodes; exact nodes.2
    have tail := ih rest fit.2.2.2.2
    have next := rowAddr upper
    intro j lo hi
    by_cases here : j < 2*i
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
      obtain ⟨start,stop⟩ := frameInterval nodes upper (show r < i by omega)
      refine ⟨by omega,?_⟩
      intro k later top
      by_cases same : k < 2*i
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
        have b := (frameInterval nodes upper (show m < i by omega)).1
        have gap := Nat.mul_le_mul_right (72*c) (show r+1 ≤ m by omega)
        rw [Nat.succ_mul] at gap
        omega
      · have b := (tail k (by omega) top).1
        have gap := Nat.mul_le_mul_right (72*c) (show r+1 ≤ i by omega)
        rw [Nat.succ_mul] at gap
        omega
    · obtain ⟨start,rest⟩ := tail j (by omega) hi
      exact ⟨by omega,rest⟩

/-- Capacity at the last level of the allocated frame table. -/
def tipLimit : Height → ℕ
  | .four => 616
  | .five => 274
  | .six => 211

private theorem dropLevel (nodes : Nodes (c::cs) i a s) :
    Nodes cs (2*i) (rowEnd a c i) s := by
  rw [Nodes] at nodes
  exact nodes.2

structure Spacing (d : Height) (s : MachineState) : Prop where
  ordered : ∀ j k, 1 ≤ j → j < k → k < 2*d.count →
    2*limitAt s j ≤ beginAt s j + beginAt s k
  indexed : ∀ j, j = 2 ∨ j = 3 → limitAt s j = beginAt s j + 32*12250

  tip : ∀ j, d.count ≤ j → j < 2*d.count →
    limitAt s j = beginAt s j + 32 * tipLimit d

theorem Spacing.move (f : Spacing d s)
    (eq : ∀ j, 1 ≤ j → j < 2*d.count →
      beginAt t j = beginAt s j ∧ limitAt t j = limitAt s j) : Spacing d t := by
  constructor
  · intro j k lo lt hi
    rw [(eq j lo (by omega)).2,(eq j lo (by omega)).1,(eq k (by omega) hi).1]
    exact f.ordered j k lo lt hi
  · intro j child
    have size : 1 < d.count := by cases d <;> decide
    obtain ⟨a,b⟩ := eq j (by omega) (by omega)
    rw [a,b]
    exact f.indexed j child
  · intro j leaf hi
    have width := Stores.Owner.Heap.width d
    obtain ⟨a,b⟩ := eq j (by omega) hi
    rw [a,b]
    exact f.tip j leaf hi

theorem allocatedSpacing (nodes : Nodes (caps d) 1 0x104000 s) : Spacing d s := by
  have all := rowSpacing nodes (fits d)
  constructor
  · intro j k lo lt hi
    exact (all j lo (by omega)).2 k lt hi
  · intro j child
    change Nodes (0 :: 12250 :: 2640 :: 1250 :: (Stores.Owner.capacity d).drop 4) 1 0x104000 s at nodes
    rw [Nodes] at nodes
    obtain ⟨r,lt,rfl⟩ : ∃ r, r < 2 ∧ j = 2+r := ⟨j-2,by omega,by omega⟩
    have eq := (frameInterval nodes.2 (by decide) lt).2
    change limitAt s (2+r) = beginAt s (2+r) + 32*12250 at eq
    exact eq
  · intro j leaf hi
    obtain ⟨r,lt,rfl⟩ : ∃ r, r < d.count ∧ j = d.count + r :=
      ⟨j-d.count,by omega,by omega⟩
    cases d
    · change Nodes [0,12250,2640,1250,616] 1 0x104000 s at nodes
      change r < 16 at lt
      exact (frameInterval (dropLevel (dropLevel (dropLevel (dropLevel nodes)))) (by decide) lt).2
    · change Nodes [0,12250,2640,1250,162,274] 1 0x104000 s at nodes
      change r < 32 at lt
      exact (frameInterval (dropLevel (dropLevel (dropLevel (dropLevel (dropLevel nodes))))) (by decide) lt).2
    · change Nodes [0,12250,2640,1250,162,77,211] 1 0x104000 s at nodes
      change r < 64 at lt
      exact (frameInterval (dropLevel (dropLevel (dropLevel (dropLevel (dropLevel (dropLevel nodes)))))) (by decide) lt).2

theorem initialSpacing (start : SearchStart d s t) : Spacing d t := by
  obtain ⟨_,ready,_⟩ := start.installed
  obtain ⟨w,nodes,prior,_⟩ := ready.allocated
  apply (allocatedSpacing nodes).move
  intro j lo hi
  have width := Stores.Owner.Heap.width d
  have loc := Stores.Owner.Lazy.frame_nat (show j < 128 by omega)
  constructor
  · rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
  · have off : (8 : Word).toNat = 8 := rfl
    have keep := prior (framePtr j + 8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
    unfold limitAt TopSeek.word
    rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory Bounds beginAt endAt limitAt headPtr)
open Stores.Owner.LogRows
open Stores.Owner.Lazy (record)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain loaded)
variable {s t u v : MachineState} {d : Height} {j k n i : ℕ}
  {q : Word} {xs : List Word} {a : Fin 128} {c : ℕ → ℕ}

theorem recordRange (b : Bounds d s j n) (lt : i < n) :
    beginAt s j ≤ (record s j i).toNat ∧ (record s j i).toNat + 32 ≤ limitAt s j := by
  have eq : (record s j i).toNat = beginAt s j + 32*i := (b.records le_rfl).addr lt.le
  have stop := b.size
  have count := b.count
  omega

theorem pendingRange (b : Bounds d s j n) (room : endAt s j < limitAt s j) :
    beginAt s j ≤ (record s j n).toNat ∧ (record s j n).toNat + 32 ≤ limitAt s j := by
  have eq : (record s j n).toNat = beginAt s j + 32*n := (b.records le_rfl).addr le_rfl
  have stop := b.room room
  have count := b.count
  omega

def InTable (s : MachineState) (j : ℕ) (q : Word) : Prop :=
  beginAt s j ≤ q.toNat ∧ q.toNat + 4 ≤ limitAt s j + 512

theorem terminalRange (b : Bounds d s j n)
    (chain : Chain s (cells (headPtr s j) a) xs q)
    (used : ∀ x ∈ xs, ∃ m, m < n ∧ x = record s j m) : InTable s j q := by
  have hi := b.high
  have count := b.count
  have stop := b.size
  unfold InTable
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · have pos : (headPtr s j).toNat = limitAt s j := rfl
    rw [cells,cell,BitVec.toNat_add,pos,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨m,lt,rfl⟩ := used x hx
    obtain ⟨lo,top⟩ := recordRange b lt
    have off : (28 : Word).toNat = 28 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

theorem Spacing.terminals {p : Word} (f : Spacing d s) (left : j = 2 ∨ j = 3)
    (right : k = 2 ∨ k = 3) (ne : j ≠ k) (x : InTable s j p) (y : InTable s k q) : p ≠ q := by
  have size : 1 < d.count := by cases d <;> decide
  have l := f.indexed j left
  have r := f.indexed k right
  rintro rfl
  unfold InTable at x y
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := f.ordered j k (by omega) lt (by omega)
    omega
  · have := f.ordered k j (by omega) gt (by omega)
    omega

theorem Spacing.opposite {items : Fin 128 → List Word} {ends : Fin 128 → Word}
    (f : Spacing d s) (inv : Inventory d s c)
    (left : j = 2 ∨ j = 3) (right : k = 2 ∨ k = 3) (ne : j ≠ k)
    (l : Chain s (cells (headPtr s j) a) xs q) (r : Chain t (cells (headPtr s j) a) xs q)
    (live : ∀ x ∈ xs, ∃ m, m < c j ∧ x = record s j m)
    (b : Buckets s t (cells (headPtr s k)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c k ∧ x = record s k m)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v q xs) :
    Buckets u v (cells (headPtr s k)) items ends := by
  have size : 1 < d.count := by cases d <;> decide
  have active := terminalRange (inv.cells j (by omega) (by omega)) l live
  have both (i : Fin 128) := out.other
    (l.keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d s)) rfl) (r.keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d t)) rfl)
    ((b.left i).keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d s)) rfl)
    ((b.right i).keep (t := Alias29.U2752.LogHeads.Append.loaded (appending d t)) rfl)
    (f.terminals left right ne active
      (terminalRange (inv.cells k (by omega) (by omega)) (b.left i) (used i)))
  exact ⟨fun i => (both i).1,fun i => (both i).2,b.apart⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory PairedInventory Update endAt limitAt bump width)
open Stores.Owner.Lazy (record)
open PathWire (Occupied words)
variable {s t u v : MachineState} {d : Height} {j : ℕ} {c : ℕ → ℕ}

theorem HeapOnly.update (f : HeapOnly s u) : Update s u 1 0 := by
  refine ⟨by decide,?_,?_,fun x lo hi _ _ => f x (.inl (by omega))⟩
  · rw [TopSeek.first,TopSeek.first,f _ (by decide)]
  · rw [endAt,endAt,TopSeek.word,TopSeek.word,f _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem HeapOnly.inventory (f : HeapOnly s u) (inv : Inventory d s c) :
    Inventory d u c := by
  have eq : bump c 1 0 = c := by funext i; simp [bump]
  have hi : 1 < 2*d.count := by have := width d; omega
  rw [← eq]
  exact inv.move f.update (by simpa using (inv.cells 1 le_rfl hi).size)

theorem HeapOnly.room (f : HeapOnly s u) (hj : j < 128) (room : endAt s j < limitAt s j) :
    endAt u j < limitAt u j := by
  have endEq := f.update.length hj
  have lim : limitAt u j = limitAt s j := congrArg BitVec.toNat (f.update.field hj 8 (by decide))
  simpa [endEq,lim] using room

def CommonWrite (s t u v : MachineState) : Prop :=
  ∀ q, t.getMem q = s.getMem q → v.getMem q = u.getMem q

theorem CommonWrite.store {q : Word} {w : BitVec 32}
    (l : u.mem = (s.setWord32 q w).mem) (r : v.mem = (t.setWord32 q w).mem) :
    CommonWrite s t u v := by
  intro x same
  have a : u.getMem x = (s.setWord32 q w).getMem x := congrFun l x
  have b : v.getMem x = (t.setWord32 q w).getMem x := congrFun r x
  rw [a,b,WordMem.setWord32_eq,WordMem.setWord32_eq]
  by_cases hit : x = alignToDword q
  · subst x
    rw [MachineState.getMem_setMem_eq,MachineState.getMem_setMem_eq,same]
  · rw [MachineState.getMem_setMem_ne hit,MachineState.getMem_setMem_ne hit,same]

theorem CommonWrite.label (f : CommonWrite s t u v) (x : Word) (same : words t x = words s x) :
    words v x = words u x := by
  obtain ⟨lo,hi⟩ := Prod.mk.inj same
  exact Prod.ext (f x lo) (f (x+8) hi)

theorem CommonWrite.frames (f : CommonWrite s t u v) (l : HeapOnly s u) (r : HeapOnly t v)
    (inv : PairedInventory d c s t) : PairedInventory d c u v := by
  have size := (width d).2
  have old (x : Word) (live : Occupied d c u x) : Occupied d c s x := by
    obtain ⟨i,m,lo,hi,lt,addr⟩ := live
    rw [record,l.update.first (show i < 128 by omega)] at addr
    exact ⟨i,m,lo,hi,lt,addr⟩
  refine ⟨l.inventory inv.left,r.inventory inv.right,?_,
    fun x hx => f.label x (inv.live.label x (old x hx)),
    fun x hx => f _ (inv.live.child x (old x hx))⟩
  intro i lo hi
  rw [r.update.first (show i < 128 by omega),l.update.first (show i < 128 by omega),
    inv.starts i lo hi]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Stores.Owner (Height)
open Stores.Owner.LogRows
open Stores.Owner.Heap (PairedInventory endAt limitAt bump headPtr)
open Stores.Owner.Lazy (record frame_span frame_nat)
open Alias29.U2752.LogHeads.Append (loaded clobber Accept Outcome)
open Uniform2752.Digest (Place)
open PathWire (words)
variable {s t u v : MachineState} {d : Height} {j n : ℕ} {c : ℕ → ℕ}
  {q : Word} {xs : List Word} {k : Fin 128}

theorem commitStable (a : AtSave d s j n) (hi : j < 128) :
    StableWords s (committed d s) := by
  have loc := frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : 0x101000 ≤ (alignToDword (s.getReg .x4+4)).toNat ∧
      (alignToDword (s.getReg .x4+4)).toNat < 0x103000 := by
    rw [a.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have keep (x : Word) (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) :
      (committed d s).getMem x = s.getMem x := by
    change (s.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).getMem x = _
    rw [WordMem.setWord32_eq]
    apply MachineState.getMem_setMem_ne
    rintro rfl
    omega
  exact ⟨fun x hx => keep x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩

theorem commitSteps (a : AtSave d s j n) (hi : j < 128) :
    Steps image s 3 3 (committed d s) := by
  have valid := (frame_span hi).load 4 (by decide) (by decide)
  rw [← a.node] at valid
  exact commit_step (commit_at d) a.pc valid a.paid

theorem saveAfter (a : AtAppend d c s j k) (hj : j < 128)
    (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending d s)) u q xs 256) (f : HeapOnly s u)
    (paid : s.getReg .x7 = 0) (room : endAt s j < limitAt s j)
    (pc : u.pc = d.seek+576) : AtSave d u j (c j) := by
  have addr : u.getReg .x8 = s.getReg .x8 := out.regs .x8 (by unfold clobber; decide)
  refine ⟨pc,(out.regs .x7 (by unfold clobber; decide)).trans paid,
    (out.regs .x4 (by unfold clobber; decide)).trans a.frame,?_,f.room hj room⟩
  rw [addr,a.addr,record,record,f.update.first hj]

theorem endStep (h : Hash) (p : Place) (inv : PairedInventory d c s t)
    (child : j = 2 ∨ j = 3) (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (paid : s.getReg .x7 = 0) (paid' : t.getReg .x7 = 0)
    (label : words t (t.getReg .x8) = words s (s.getReg .x8))
    (ptr : t.getMem (t.getReg .x8+16) = s.getMem (s.getReg .x8+16))
    (left : HeapOnly s u) (right : HeapOnly t v)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v q xs)
    (ok : Accept s xs 256) (pc : u.pc = d.seek+576) :
    OwnerWalk h p u v (committed d u) (committed d v) 3 ∧
    PairedInventory d (bump c j 1) (committed d u) (committed d v) := by
  have size : 1 < d.count := by cases d <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*d.count := by omega
  have bound : j < 128 := by omega
  have room' : endAt t j < limitAt t j := by
    rw [inv.finish lo hi,show limitAt t j = limitAt s j from congrArg BitVec.toNat same]
    exact room
  have a := saveAfter l bound out.left left paid room pc
  have b := saveAfter r bound out.right right paid' room' (out.pc.trans pc)
  obtain ⟨w,lu,rv⟩ := out.saved ok
  have keep : CommonWrite s t u v := CommonWrite.store (q := q) (w := w) lu rv
  have addr : t.getReg .x8 = s.getReg .x8 :=
    r.addr.trans ((inv.address lo hi _).trans l.addr.symm)
  rw [addr] at label ptr
  have first : u.getReg .x8 = s.getReg .x8 := out.left.regs .x8 (by unfold clobber; decide)
  have second : v.getReg .x8 = t.getReg .x8 := out.right.regs .x8 (by unfold clobber; decide)
  refine ⟨OwnerWalk.ordinary h p (commitStable a bound) (commitStable b bound)
    (commitSteps a bound) (commitSteps b bound) le_rfl le_rfl ?_ rfl,?_⟩
  · change ¬ Direct.inside Issue.OwnerExit.windows (d.seek+72)
    cases d <;> decide
  · exact (both_saves h (keep.frames left right inv) lo hi a b
      (by rw [first,second,addr]; exact keep.label _ label)
      (by rw [first,second,addr]; exact keep _ ptr)).2.2
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.Owner (Height)
open Stores.OwnerOffer (Tree)
open Alias29.U2752.LogHeads.Append (one)
def rootTree : Height → Tree
  | .four => .four | .five => .five | .six => .six

theorem Paid.rootTree_eq (x : Paid) : rootTree (Attached.Route.height x.p) = x.caller := by
  unfold Attached.Route.height Paid.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

def orderedLeft (s : MachineState) :=
  if s.getReg .x14 = 0 then s.getReg .x20 else s.getReg .x16 - 32

def orderedRight (s : MachineState) :=
  if s.getReg .x14 = 0 then s.getReg .x16 - 32 else s.getReg .x20

def arranged (d : Height) (s : MachineState) :=
  ((s.setReg .x17 (orderedLeft s)).setReg .x18 (orderedRight s)).setPC (d.seek+360)

def atOffer (d : Height) (s : MachineState) := (arranged d s).setPC (rootTree d).base

variable {s : MachineState} {d : Height}

private theorem sideSteps (pc : s.pc = d.seek+176) : Steps image s 4 4 (arranged d s) := by
  have site : CodeAt image (d.seek+176)
      [0x00071863,0x000a0893,0xfe080913,0x0ac0006f,0xfe080893,0x000a0913,0x0a00006f] := by
    cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let a := s.setPC (if s.getReg .x14 = 0 then d.seek+176+4 else d.seek+176+16)
  have test : Steps image s 1 1 a := by
    refine one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    change some (s.setPC (if s.getReg .x14 != 0#64 then s.pc+16 else s.pc+4)) = _
    simp only [pc,bne_iff_ne,ne_eq,ite_not,a]
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases bit : s.getReg .x14 = 0
  · have ap : a.pc = d.seek+176+4 := by simp [a,bit]
    let b := (a.setReg .x17 (s.getReg .x20)).setPC (d.seek+176+8)
    let c := (b.setReg .x18 (s.getReg .x16-32)).setPC (d.seek+176+12)
    have first : Steps image a 1 1 b := by
      refine one (m := .alu .x17 .add (.reg .x20) (.imm 0))
        (CodeAt.fetch_at site 1 _ rfl a ap) rfl rfl ?_
      change some ((a.setReg .x17 (s.getReg .x20 + 0#64)).setPC (a.pc+4)) = _
      rw [BitVec.add_zero,ap]
      cases d <;> rfl
    have second : Steps image b 1 1 c := by
      refine one (m := .alu .x18 .add (.reg .x16) (.imm 18446744073709551584))
        (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
      change some ((b.setReg .x18 (s.getReg .x16 + 18446744073709551584#64)).setPC (b.pc+4)) = _
      rw [minus]
      cases d <;> rfl
    have jump : Steps image c 1 1 (arranged d s) := by
      refine one (m := .jal .x0 172) (CodeAt.fetch_at site 3 _ rfl c rfl) rfl rfl ?_
      rw [Micro.exec,arranged,orderedLeft,orderedRight,if_pos bit,if_pos bit]
      cases d <;> rfl
    exact ((test.trans first).trans second).trans jump
  · have ap : a.pc = d.seek+176+16 := by simp [a,bit]
    let b := (a.setReg .x17 (s.getReg .x16-32)).setPC (d.seek+176+20)
    let c := (b.setReg .x18 (s.getReg .x20)).setPC (d.seek+176+24)
    have first : Steps image a 1 1 b := by
      refine one (m := .alu .x17 .add (.reg .x16) (.imm 18446744073709551584))
        (CodeAt.fetch_at site 4 _ rfl a ap) rfl rfl ?_
      change some ((a.setReg .x17 (s.getReg .x16 + 18446744073709551584#64)).setPC (a.pc+4)) = _
      rw [minus,ap]
      cases d <;> rfl
    have second : Steps image b 1 1 c := by
      refine one (m := .alu .x18 .add (.reg .x20) (.imm 0))
        (CodeAt.fetch_at site 5 _ rfl b rfl) rfl rfl ?_
      change some ((b.setReg .x18 (s.getReg .x20 + 0#64)).setPC (b.pc+4)) = _
      rw [BitVec.add_zero]
      cases d <;> rfl
    have jump : Steps image c 1 1 (arranged d s) := by
      refine one (m := .jal .x0 160) (CodeAt.fetch_at site 6 _ rfl c rfl) rfl rfl ?_
      rw [Micro.exec,arranged,orderedLeft,orderedRight,if_neg bit,if_neg bit]
      cases d <;> rfl
    exact ((test.trans first).trans second).trans jump

theorem offerSteps (pc : s.pc = d.seek+176) (root : s.getReg .x4 = s.getReg .x6) :
    Steps image s 5 5 (atOffer d s) := by
  have site : CodeAt image (d.seek+360) [0x24620063] := by
    cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have branch : Steps image (arranged d s) 1 1 (atOffer d s) := by
    refine one (m := .branch .eq .x4 .x6 576)
      (CodeAt.fetch_at site 0 _ rfl _ (show (arranged d s).pc = d.seek+360+0 from
        (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,CmpOp.eval,show (arranged d s).getReg .x4 = (arranged d s).getReg .x6 from root,
      if_pos (by simp)]
    cases d <;> rfl
  exact (sideSteps pc).trans branch
end

#print axioms offerSteps
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
