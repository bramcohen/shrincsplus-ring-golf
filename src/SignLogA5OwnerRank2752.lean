import SignLogA5OfferPair2752
import SignLogOwnerExit2752
import SignLogOwnerResumeScan2752
import SignLogOwnerTableStep2752
import SignLogOwnerScanTables2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap.OwnerPass (ownerRegion regionFrame credit)
open Alias29.U2752.Retained (Kept)
open Issue (ownerStop Prefix)
open Uniform2752.Digest (Place)
structure StableWords (s t : MachineState) : Prop where
  region : regionFrame s t
  pos : t.getMem 0x100008 = s.getMem 0x100008
  pad : t.getMem 0x18f8 = s.getMem 0x18f8
  count : t.getMem 0x100010 = s.getMem 0x100010

variable {s t u v a b : MachineState} {h : Hash} {p : Place} {n m L R : ℕ}

theorem StableWords.quiet (f : StableWords s t) : OwnerQuiet s t := by
  refine ⟨⟨fun q hq => f.region q (by unfold ownerRegion; omega),
    fun q hq => f.region q (by unfold ownerRegion; omega),
    fun q hq => f.region q (by unfold ownerRegion; have := hq.bounds; omega),f.pos⟩,?_,f.pad⟩
  unfold Stores.OwnerOffer.count
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,
    show alignToDword 0x100010 = 0x100010 from rfl,f.count]

theorem StableWords.kept (f : StableWords s t) : Kept s t :=
  .of_frame fun q hq => f.quiet.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1)

structure OwnerWalkFor (h g : Hash) (p : Place) (s t u v : MachineState) (n : ℕ) : Prop where
  left : StableWords s u
  right : StableWords t v
  physicalRun : ∃ i, good h ownerStop (.leaf p) s u i ∧ i ≤ n
  modelRun : ∃ j, good g ownerStop (.leaf p) t v j ∧ j ≤ n

abbrev OwnerWalk (h : Hash) (p : Place) (s t u v : MachineState) (n : ℕ) (g : Hash := h) :=
  OwnerWalkFor h g p s t u v n

theorem OwnerWalk.physical (f : OwnerWalk h p s t u v n) :
    ∃ i, Prefix image h ownerStop s u i ∧ i ≤ n := by
  obtain ⟨i,path,le⟩ := f.physicalRun
  exact ⟨i,path.1,le⟩

#print axioms OwnerWalk.physical

theorem OwnerWalkFor.ordinary {i j : ℕ} (h g : Hash) (p : Place)
    (left : StableWords s u) (right : StableWords t v)
    (l : Steps image s i i u) (r : Steps image t j j v) (li : i ≤ n) (rj : j ≤ n)
    (out : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (same : v.pc = u.pc) :
    OwnerWalkFor h g p s t u v n := by
  have dry := drySteps (Issue.OwnerExit.stopped g r (by rw [same]; exact out)) r
  have first := drySteps (Issue.OwnerExit.stopped h l out) l
  exact ⟨left,right,⟨i,⟨first.1,[],first.2,by simp⟩,li⟩,j,⟨dry.1,[],dry.2,by simp⟩,rj⟩

theorem OwnerWalk.ordinary {i j : ℕ} (h : Hash) (p : Place)
    (left : StableWords s u) (right : StableWords t v)
    (l : Steps image s i i u) (r : Steps image t j j v) (li : i ≤ n) (rj : j ≤ n)
    (out : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (same : v.pc = u.pc) :
    OwnerWalk h p s t u v n :=
  OwnerWalkFor.ordinary h h p left right l r li rj out same

#print axioms OwnerWalkFor.ordinary

theorem OwnerWalkFor.held {g : Hash} (f : OwnerWalkFor h g p s t u v n) (k : Held a b s t) :
    Held a b u v := k.quiet f.left.quiet f.right.quiet

#print axioms OwnerWalkFor.held

theorem OwnerWalk.held (f : OwnerWalk h p s t u v n) (k : Held a b s t) :
    Held a b u v := k.quiet f.left.quiet f.right.quiet

theorem OwnerWalk.prepend {P : MachineState → Prop} (f : OwnerWalk h p s t u v n)
    (tail : pairBudgetFor P h p u v (L + credit u) (R + credit v)) :
    pairBudgetFor P h p s t (L+n + credit s) (R+n + credit t) := by
  obtain ⟨i,pl,li⟩ := f.physical
  obtain ⟨j,pr,rj⟩ := f.modelRun
  rw [f.left.quiet.cost,f.right.quiet.cost] at tail
  exact tail.prepend pl f.left.region.lower f.left.quiet.tables f.left.kept pr (by omega) (by omega)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (cur selected)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word} {q : Word}

theorem cursorStable (f : OffCursor s u) : StableWords s u := by
  refine ⟨?_,f _ (by decide),f _ (by decide),f _ (by decide)⟩
  intro x hx
  apply f
  rintro rfl
  exact absurd hx (by unfold LogCap.OwnerPass.ownerRegion; decide)

theorem cursorLive (f : OffCursor s u) {x : Word} (live : Occupied d c s x) :
    Occupied d c u x := by
  obtain ⟨j,i,lo,hi,lt,rfl⟩ := live
  have width := Stores.Owner.Heap.width d
  refine ⟨j,i,lo,hi,lt,?_⟩
  rw [Stores.Owner.Lazy.record,Stores.Owner.Lazy.record,f.start j (by omega)]

structure RootScan (h : Hash) (p : Place) (d : Height) (c : ℕ → ℕ)
    (s t u v : MachineState) (xs : List Word) (q : Word) : Prop where
  walk : OwnerWalk h p s t u v 14
  dryLeft : ∃ i, Dry h s u i ∧ i ≤ 14
  dryRight : ∃ j, Dry h t v j ∧ j ≤ 14
  out : Scanned (scanning d s) (scanning d t) u v xs
  pc : u.pc = (if xs = [] then d.seek+204 else d.seek+176)
  frames : PairedInventory d c u v
  live : ∀ x ∈ xs, Occupied d c u x
  tail : ∀ x ys, xs = x::ys → Alias29.U2752.LogHeads.Scan.selected u = x+28 ∧ Alias29.U2752.LogHeads.Scan.selected v = x+28 ∧
    Chain u (Alias29.U2752.LogHeads.Scan.selected u) ys q ∧ Chain v (Alias29.U2752.LogHeads.Scan.selected v) ys q

theorem rootScan (h : Hash) (p : Place) (frames : PairedInventory d c s t)
    (l : AtScan d s) (r : AtScan d t)
    (a : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q) (b : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q)
    (live : ∀ x ∈ xs, Occupied d c s x) :
    ∃ u v, RootScan h p d c s t u v xs q := by
  obtain ⟨u,v,i,j,left,right,li,rj,out,pc⟩ :=
    both_scans l.pc r.pc l.ready r.ready (r.root.trans l.root.symm) a b
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [pc]
    split <;> cases d <;> decide
  have off : OffCursor s u ∧ OffCursor t v := out.off l.root
  have walk := OwnerWalk.ordinary h p (cursorStable off.1) (cursorStable off.2)
    left right li rj outside out.pc
  have first := drySteps (Issue.OwnerExit.stopped h left outside) left
  have second := drySteps (Issue.OwnerExit.stopped h right (by rw [out.pc]; exact outside)) right
  refine ⟨u,v,walk,⟨i,first,li⟩,⟨j,second,rj⟩,out,pc,off_frames off.1 off.2 frames,
    fun x hx => cursorLive off.1 (live x hx),?_⟩
  rintro x ys rfl
  have used : ∀ z ∈ x::ys, Stores.OwnerOffer.Entry z := fun z hz => (live z hz).entry frames.left
  have ls : (cur s).toNat < 0x104000 := by rw [cur,l.root]; decide
  have rs : (cur t).toNat < 0x104000 := by rw [cur,r.root]; decide
  obtain ⟨ul,ua⟩ := scan_suffix l.ready out.left (a.keep (t := scanning d s) rfl) used ls
  obtain ⟨vr,vb⟩ := scan_suffix r.ready out.right (b.keep (t := scanning d t) rfl) used rs
  exact ⟨ul,vr,ua,vb⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.Owner (Height)
open Stores.Owner.Heap (headPtr Inventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain)
variable {s t : MachineState} {d : Height} {c : ℕ → ℕ} {j : ℕ} {q : Word}

def HeadRoom (s : MachineState) : Prop :=
  ∀ j, j = 2 ∨ j = 3 → (headPtr s j).toNat + 512 ≤ 0x800000

theorem headRoom (a : SearchStart d s t) : HeadRoom t := by
  obtain ⟨_,ready,_⟩ := a.installed
  obtain ⟨w,nodes,prior,_⟩ := ready.allocated
  intro j hj
  have keep : headPtr t j = headPtr w j := by
    unfold headPtr TopSeek.word
    rw [prior _ (by rcases hj with rfl|rfl <;> decide)]
  rw [keep]
  rcases hj with rfl|rfl
  · have h : (headPtr w 2).toNat = 0x104000 + 0*(72*12250) + 32*12250 :=
      installedHead nodes 0 (by decide)
    rw [h]; decide
  · have h : (headPtr w 3).toNat = 0x104000 + 1*(72*12250) + 32*12250 :=
      installedHead nodes 1 (by decide)
    rw [h]; decide

theorem HeadRoom.scan (a : HeadRoom s) (f : OffCursor s t) : HeadRoom t := by
  intro j hj
  unfold headPtr
  rw [f.field (show j < 128 by omega) 8 (.inl rfl)]
  exact a j hj

def heapWrite (q : Word) : Prop := 0x104000 ≤ q.toNat ∧ q.toNat < 0x800000

theorem HeadRoom.link {k : Fin 128} {xs : List Word} (a : HeadRoom s)
    (inv : Inventory d s c) (child : j = 2 ∨ j = 3)
    (chain : Chain s (cells (headPtr s j) k) xs q)
    (used : ∀ x ∈ xs, PathWire.Occupied d c s x) : heapWrite q := by
  unfold heapWrite
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · have size : 1 < d.count := by cases d <;> decide
    have lo := (inv.cells j (by omega) (by omega)).head_range.1
    have hi := a j child
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨lo,hi,_⟩ := (used x hx).entry inv
    have off : (28 : Word).toNat = 28 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

def HeapOnly (s t : MachineState) : Prop :=
  ∀ x : Word, x.toNat < 0x104000 ∨ 0x800000 ≤ x.toNat → t.getMem x = s.getMem x

theorem HeapOnly.store {w : BitVec 32} (addr : heapWrite q)
    (mem : t.mem = (s.setWord32 q w).mem) : HeapOnly s t := by
  intro x hx
  have eq : t.getMem x = (s.setWord32 q w).getMem x := congrFun mem x
  rw [eq,WordMem.setWord32_eq]
  apply MachineState.getMem_setMem_ne
  rintro rfl
  unfold heapWrite at addr
  rw [alignToDword_toNat] at hx
  omega

theorem HeapOnly.stable (f : HeapOnly s t) : StableWords s t :=
  ⟨fun x hx => f x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    f _ (by decide),f _ (by decide),f _ (by decide)⟩

theorem HeadRoom.store (a : HeadRoom s) (f : HeapOnly s t) : HeadRoom t := by
  intro j hj
  have keep : headPtr t j = headPtr s j := by
    unfold headPtr TopSeek.word
    rw [f _ (by rcases hj with rfl|rfl <;> decide)]
  rw [keep]
  exact a j hj
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (headPtr PairedInventory Inventory endAt limitAt)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Accept loaded)
open Uniform2752.Digest (Place)
variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat}
  {k : Fin 128} {items : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem headWrite (h : Hash) (p : Place) (heads : HeadRoom s) (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) :
    ∃ u v, OwnerWalk h p s t u v 2568 ∧ HeapOnly s u ∧ HeapOnly t v ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u v (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u v (cells (headPtr s j)) items ends) := by
  have a := at_candidates frames child l r low high (used k)
  have right := table.right k
  rw [← same] at right
  obtain ⟨u,v,i,m,left,right,li,mr,out,yes,no⟩ := both_appends l.pc r.pc
    (l.indexed frames.left child (table.left k)) (r.indexed frames.right child right) a
  let x := Alias29.U2752.LogHeads.Append.loaded (appending d s)
  let y := Alias29.U2752.LogHeads.Append.loaded (appending d t)
  have b : Buckets x y (cells (headPtr x j)) items ends :=
    ⟨fun i => (table.left i).keep (t := x) rfl,
      fun i => (table.right i).keep (t := y) rfl,table.apart⟩
  have next : Candidates x y (items k) := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  have inv : Inventory d x c := frames.left.kept rfl
  have size : 1 < d.count := by cases d <;> decide
  have occupied : ∀ z ∈ items k, PathWire.Occupied d c s z := by
    intro z hz
    obtain ⟨r,lt,eq⟩ := used k z hz
    exact ⟨j,r,by omega,by omega,lt,eq⟩
  have addr := heads.link frames.left child (table.left k) occupied
  have stores : HeapOnly s u ∧ HeapOnly t v := by
    by_cases ok : Accept s (items k) 256
    · obtain ⟨w,lu,rv⟩ := out.saved ok
      exact ⟨HeapOnly.store (w := w) addr lu,HeapOnly.store (w := w) addr rv⟩
    · obtain ⟨lu,rv⟩ := out.miss ok
      exact ⟨fun q _ => congrFun lu q,fun q _ => congrFun rv q⟩
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    by_cases ok : Accept s (items k) 256
    · rw [yes ok]; cases d <;> decide
    · rw [no ok]; cases d <;> decide
  have walk := OwnerWalk.ordinary h p stores.1.stable stores.2.stable
    left right li mr outside out.pc
  refine ⟨u,v,walk,stores.1,stores.2,out,?_,?_⟩
  · intro ok
    exact ⟨yes ok,b.accepted (inv.cells j (by omega) (by omega)) room used l.addr l.zero r.zero
      next out ok⟩
  · intro bad
    exact ⟨no bad,b.miss out bad⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap.OwnerPass (suffix suffix_old suffix_new retryOfBack)
open Stores.OwnerOffer (Tree miss_return)
open Stores.OwnerOffer.Callback (Back)
open Attached.Route (height)
open Uniform2752.Digest (Place)
structure MissSite (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = l.pc 55
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = l.link
  stack : s.getReg .x2 = 0x18d0

variable {l : Tree} {s t : MachineState} {L R : ℕ}

theorem MissSite.dry (f : MissSite l s) (h : Hash) :
    ∃ u, Dry h s u 3 ∧ Back l u 0 ∧ u.getReg .x2 = 0x18d0 ∧ u.mem = s.mem := by
  obtain ⟨u,run,pc,zero,sp,_,mem⟩ := miss_return f.pc f.ctrl f.link
  have ok : Walk.ownerCheck (suffix l) 3 s.pc := by rw [f.pc]; cases l <;> decide +kernel
  have steps := Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl
  have pre := Issue.OwnerExit.stopped h steps (by rw [pc]; cases l <;> decide)
  exact ⟨u,drySteps pre steps,⟨pc,zero⟩,sp.trans f.stack,mem⟩

theorem heapMiss {P : MachineState → Prop} (h : Hash) (p : Place) (left : MissSite l s) (right : MissSite l t)
    (ml : 7 ≤ L) (mr : 7 ≤ R) : pairBudgetFor P h p s t L R := by
  obtain ⟨u,dry,back,sp,mem⟩ := left.dry h
  obtain ⟨v,path,other,_,_⟩ := right.dry h
  have f : HeapOnly s u := fun q _ => congrFun mem q
  exact ⟨u,v,3,3,dry.1,⟨path.1,[],path.2,by simp⟩,
    .inr ⟨49,49,retryOfBack back,retryOfBack other,sp,f.stable.region.lower,
      f.stable.quiet.tables,f.stable.kept,ml,mr⟩⟩

theorem Paid.missPC (x : Paid) : (height x.p).miss = x.caller.pc 55 := by
  unfold height Paid.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem fullWalk (h : Hash) (p : Place) {d : Stores.Owner.Height}
    (a : s.pc = d.seek+600) (b : t.pc = d.seek+600) :
    OwnerWalk h p s t (s.setPC d.miss) (t.setPC d.miss) 1 := by
  have unchanged (u : MachineState) : HeapOnly u (u.setPC d.miss) := fun _ _ => rfl
  exact OwnerWalk.ordinary h p (unchanged s).stable (unchanged t).stable
    (Stores.Owner.LogRows.full_exit a) (Stores.Owner.LogRows.full_exit b) le_rfl le_rfl
    (by change ¬ Direct.inside Issue.OwnerExit.windows d.miss; cases d <;> decide) rfl
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.OwnerOffer (query count)
open Stores.OwnerOffer.Callback (Done Resume)
open Uniform2752.Digest (Place)
theorem pairBudgetFor.weaken {P : MachineState → Prop} {h : Hash} {p : Place} {s t : MachineState} {L R M N : ℕ}
    (f : pairBudgetFor P h p s t L R) (l : L ≤ M) (r : R ≤ N) : pairBudgetFor P h p s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨x,y,a,b⟩ | ⟨k,m,x,y,sp,fr,cf,kept,a,b⟩
  · exact .inl ⟨x,y,a.trans l,b.trans r⟩
  · exact .inr ⟨k,m,x,y,sp,fr,cf,kept,a.trans l,b.trans r⟩

abbrev OwnerInv := MachineState → MachineState → ℕ → Prop

inductive Phase (x : Paid) (a b : MachineState) (I : OwnerInv)
    (s t : MachineState) (n : ℕ) : Prop where
  | miss (l : MissSite x.caller s) (r : MissSite x.caller t) (room : 7 ≤ n)
  | move {u v : MachineState} {k m : ℕ} (walk : OwnerWalk x.h x.p s t u v k)
      (next : I u v m) (room : m+k ≤ n) (less : m < n)
  | offer {d : Stores.Owner.Height} {c : ℕ → ℕ} (roots : Roots d c s t)
      (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
      (room : 84845 ≤ n)
      (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
        i.getReg .x10 = 1 → j.getReg .x10 = 1 → OfferReads x s ∧ OfferReads x t)
      (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
        Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
        j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s → I i j n)

variable {x : Paid} {a b d w u z : MachineState} {y : ℕ} {I : OwnerInv}

def Advances (x : Paid) (a b : MachineState) (I : OwnerInv) : Prop :=
  ∀ s t n, Held a b s t → I s t n → Phase x a b I s t n

theorem Front.ownerInduction (f : Front x d w y u z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (progress : Advances x a b I) (rank : ℕ) :
    ∀ s t n, n + slots s = rank → Held a b s t → I s t n →
      pairBudget x.h x.p s t (n + credit s) (n + credit t) := by
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro s t n eq held inv
    cases progress s t n held inv with
    | miss l r room => exact heapMiss x.h x.p l r (by omega) (by omega)
    | @move i j k m walk next room less =>
      have same : slots i = slots s := by unfold slots; rw [walk.left.quiet.number]
      have tail := ih (m + slots i) (by omega) i j m rfl (walk.held held) next
      exact (walk.prepend tail).weaken (by omega) (by omega)
    | offer roots l r more room select again =>
      apply f.offerPair launch init held roots l r more room room
        (fun i j di dj hi hj => ⟨select i j di dj hi hj,id⟩)
      intro i j left right go go' keep pc pos dec
      exact ih (n + slots i) (by omega) i j n rfl keep
        (again i j left right go go' keep pc pos dec)

def ownerAllowance : ℕ :=
  320*63620 + 40*1150000 + 2568*24500 + 11*23224848 + 500000 +
    450*13504 + 267*4480 + 63620 + 84845

theorem ownerAllowance_exact : ownerAllowance + 158869778 + 114772490 = 666311421 := by
  decide

theorem Front.ownerBudget {n : ℕ} (f : Front x d w y u z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (progress : Advances x a b I)
    (start : I a b n) (limit : n ≤ 507441643) :
    pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := f.ownerInduction launch init progress (n + slots a) a b n rfl f.held start
  rw [f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)
end

#print axioms Front.ownerBudget
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
