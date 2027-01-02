import SignLogCapChildEmptyBanks2752
import SignLogCapChildBankSlots2752
import SignLogCapChildBumpData2752
import SignLogCapChildRootDraw2752
import SignLogCapChildFilledArrival2752
import SignLogCapChildRebased2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (head Planted OwnerData ReadyArrival Insertion Inserted Boundary Fixed raised TwoBanks)
variable {X : OwnerData} {reserve : Nat}

theorem HeapKeep.zeroHeads (keep : HeapKeep h c s t) (lo : 2 ≤ i) (hi : i < 4)
    (zero : ∀ j, j < 64 → s.getMem (LogHeads.slot ((childLayout h).limit i) j) = 0) :
    ∀ k, LogHeads.Append.pointer t (head ((childLayout h).limit i) k) = 0 := by
  have cap := (childCaps (h := h) lo hi).1
  have room := (childLayout h).limit_room lo cap
  have sep := (childLayout h).ordered lo hi
  apply headZero lo cap
  intro j hj
  have addr : (LogHeads.slot ((childLayout h).limit i) j).toNat =
      (childLayout h).base i + 32*12250 + 8*j := by
    unfold LogHeads.slot Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.limit
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,cap]
    omega
  exact (keep.bank _ (by omega) (by omega)).trans (zero j hj)

theorem firstRootLimit (f : Placed (childLayout h) h t c)
    (lo : 2 ≤ i) (hi : i < 4) :
    LogHeads.Append.pointer t (framePtr i + 8) = (childLayout h).limit i := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have e := f.limits i lo (by omega)
  have align : (framePtr i).toNat % 8 = 0 := by rw [Lazy.frame_nat (by omega)]; omega
  change (word t (framePtr i) 8).toNat = _ at e
  have eq := congrArg (BitVec.ofNat 64) e
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact (TopSeek.word_eq_getWord32 align t 8).symm.trans eq

theorem firstBanks (r : Ready h u s) (prog : Progress h 2 s t c d)
    (f : Placed (childLayout h) h t d) (l : OwnerOffer.Tree) (p : Place) :
    Planted (childLayout h).occupiedSpace l p t true [] ((childLayout h).limit 2)
      (fun _ => []) (head ((childLayout h).limit 2)) ∧
    Planted (childLayout h).occupiedSpace l p t false [] ((childLayout h).limit 3)
      (fun _ => []) (head ((childLayout h).limit 3)) := by
  obtain ⟨w,clear⟩ := r.clearBanks
  have lo := (childCaps (h := h) (j := 2) (by decide) (by decide)).1
  have hi := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  exact ⟨(childLayout h).planted (by decide) lo
    (firstRootLimit f (i := 2) (by decide) (by decide))
    (prog.heap.zeroHeads (i := 2) (by decide) (by decide) fun j hj => clear.zero j hj _ (.inl rfl)),
    (childLayout h).planted (by decide) hi
    (firstRootLimit f (i := 3) (by decide) (by decide))
    (prog.heap.zeroHeads (i := 3) (by decide) (by decide) fun j hj => clear.zero j hj _ (.inr rfl))⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (head)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (alignedTail)
open Alias29.U2752.LogHeads.Append (pointer)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}

theorem HeapKeep.recordList {ws : List Word} (keep : HeapKeep h c s t)
    (rel : List.Forall₂ (Record s) ws xs)
    (old : ∀ x ∈ ws, (childLayout h).used c x) :
    List.Forall₂ (Record t) ws xs := by
  induction rel with
  | nil => exact .nil
  | cons data _ ih =>
    have a := old _ (List.mem_cons_self ..)
    refine .cons ?_ (ih fun w hw => old w (List.mem_cons_of_mem _ hw))
    have first := keep.records _ a 0 (by decide)
    simp only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] at first
    unfold Record
    rw [first,keep.records _ a 8 (by decide)]
    exact data

theorem HeapKeep.tailWord (keep : HeapKeep h c s t) (old : (childLayout h).used c q) :
    pointer t (q+28) = pointer s (q+28) := by
  have e := ((childLayout h).used_pool c).entry q old
  have eq : alignToDword (q+28) = q+24 := by
    have off : (24 : Word).toNat = 24 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [alignedTail e,BitVec.toNat_add_of_lt (by have := e.2.1; omega)]
    omega
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,eq,keep.records q old 24 (by decide)]

theorem HeapKeep.headWord (keep : HeapKeep h c s t) (lo : 2 ≤ i) (hi : i < 4) (k : Fin 128) :
    pointer t (head ((childLayout h).limit i) k) =
      pointer s (head ((childLayout h).limit i) k) := by
  have cap := (childCaps (h := h) lo hi).1
  have room := (childLayout h).limit_room lo cap
  have sep := (childLayout h).ordered lo hi
  have bounds : 0x104000 ≤ (alignToDword (head ((childLayout h).limit i) k)).toNat ∧
      (alignToDword (head ((childLayout h).limit i) k)).toNat < (childLayout h).base 4 := by
    rw [alignToDword_toNat,(childLayout h).head_nat lo cap]
    omega
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep.bank _ bounds.1 bounds.2]

theorem slotHeld (frames : Frames h t d v) (lo : 2 ≤ i)
    (witness : ∃ n, n < d i ∧ q.toNat = (childLayout h).slot i n) :
    Held ((childLayout h).used d) t (remaining h i) q := by
  obtain ⟨n,lt,eq⟩ := witness
  have held := (frames.filled i lo n lt).held
  rw [← eq,Signer.OwnerTip.w,BitVec.ofNat_toNat,BitVec.setWidth_eq] at held
  exact held
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (Allocated preserveChain)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank BankSlots)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}

theorem slotFrame (bank : SlotBank (childLayout h) l p s b i (c i) xs ps ends)
    (side : i = if b then 2 else 3) (keep : HeapKeep h c s t)
    (f : Frames h t d v) (same : d i = c i)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h i) :
    SlotBank (childLayout h) l p t b i (d i) xs ps ends ∧
      ∀ k, ∀ x ∈ ps k, Allocated ((childLayout h).used d) t (remaining h i) x := by
  have lo : 2 ≤ i := by rw [side]; split <;> decide
  have hi : i < 4 := by rw [side]; split <;> decide
  have cap := (childCaps (h := h) lo hi).1
  have old : ∀ k, ∀ x ∈ ps k, (childLayout h).used c x := by
    intro k x hx
    obtain ⟨n,lt,eq⟩ := bank.slots k x hx
    have min : 4 ≤ h.count := by cases h <;> decide
    have room := (f.placed.window lo (by omega)).fits
    exact ⟨i,n,lo,lt,by omega,eq⟩
  have slots : BankSlots (childLayout h) i (d i) ps := by rw [same]; exact bank.slots
  have trees := fun k x hx => slotHeld f lo (slots k x hx)
  have ptr : (Site.owner l).childFrame b = framePtr i := by
    rw [side]
    cases b <;> rfl
  have pl := bank.planted
  refine ⟨⟨⟨?_,⟨⟨?_,pl.bank.dir.apart⟩,pl.bank.high,pl.bank.room⟩,?_,pl.cells⟩,slots⟩,
    fun k x hx => (trees k x hx).2.1⟩
  · rw [ptr]
    exact firstRootLimit f.placed lo hi
  · intro k
    have data := pl.bank.dir.contents k
    exact ⟨preserveChain data.chain (keep.headWord lo hi k)
      (fun x hx => keep.tailWord (old k x hx)),keep.recordList data.labels (old k)⟩
  · intro k x hx
    have tree := trees k x hx
    rw [height]
    exact ⟨tree.1,tree.2.1.weaken (childLayout h).used_sub⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open OwnerMatched (request)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (Insertion)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (rootExtension PairMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (TracePrefix)
open OwnerPath (top)

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (wideInsertion bumpData)

theorem RootHit.bumpCut (hit : RootHit l h g entry lists v j s c)
    (a : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4)
    (root : RootPair l p veto b (c j) s)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 42 ∧
      TracePrefix g ownerStop s t 42 [request s] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) ((lists j)[c j]'hit.live) t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t ∧
      Held ((childLayout h).used (bump c j)) t (remaining h j - 1 + 1) (TopHash.slot s) ∧
      t.getReg .x8 = TopHash.slot s ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      PairMemory s t := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have high : j < 2*h.count := by omega
  have room := hit.live.trans_le (a.listsOK.cap j lo high)
  have pair := pairFromHeld lo (by omega) hit.ptr hit.run.root hit.run.ready hit.left hit.right
  have frames := hit.run.frames
  have tab := frames.fields.table frames.placed lo hi hit.ptr room
  rw [(childCaps (h := h) lo near).2] at tab
  have pos : (TopHash.slot s).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq hit.ptr).trans (frames.placed.window lo high).endEq
  have slot : (childLayout h).occupiedSpace (TopHash.slot s) := ⟨j,c j,lo,room,pos⟩
  have inside : (childLayout h).used (bump c j) (TopHash.slot s) :=
    ⟨j,c j,lo,by simp [bump],room,pos⟩
  obtain ⟨t,path,trace,call,ready,cache,fr,ctrl,keep,held,addr,zero,mem⟩ :=
    rootExtension hit.pc pair tab root hit.run.ready hit.run.cache hit.run.frozen a.choices
      ((childLayout h).used_pool c) ((childLayout h).margins lo room pos)
      ((childLayout h).pool.entry _ slot) inside ((childLayout h).used_bump j) height hit.left hit.right
  rw [hit.reply] at call
  have small : (s.getReg .x4).toNat < 0x104000 := by
    rw [hit.ptr,Lazy.frame_nat (by omega)]
    omega
  have depth : remaining h j - 1 + 1 = remaining h j := by
    rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> cases h <;> rfl
  have filled := bumpData frames.filled lo room pos small mem keep cache a.choices fr call addr held
    (a.listsOK.atIndex lo high _ hit.live) depth (childCaps lo near).2
  exact ⟨t,path,trace,wideInsertion call,ready,cache,fr,ctrl,filled,held,addr,zero,mem⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (Allocated)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank SlotBanks)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
variable {X : OwnerData} {reserve : Nat}

def BankReturn (h : Height) (g : Hash) (entry : MachineState) (l : OwnerOffer.Tree)
    (p : Place) (veto : Fin (newCT 0)) (b : Bool) (j : Nat) (y : RowLabel)
    (s w : MachineState) : Prop :=
  ∃ t u link, PairMemory s t ∧ CacheOK g entry t ∧ Frozen entry t ∧
    t.getReg .x8 = TopHash.slot s ∧ Insertion (childLayout h).occupiedSpace l p veto b j y t ∧
    LinkCell (childLayout h).occupiedSpace link ∧ Inserted (.owner l) t u link ∧
    Boundary (.owner l) (raised ((Site.owner l).returned u)) w ∧
    Site.Fixed (raised ((Site.owner l).returned u)) w ∧ ChildReady w ∧
    MenuSame (raised ((Site.owner l).returned u)) w

theorem sideHeight (side : j = if b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1) :
    top (PathWire.owner (PathWire.profile p)) = remaining h j := by
  rw [height,side]
  cases b <;> cases h <;> rfl

theorem walkBanks (f : Frames h t d v) (side : j = if b then 2 else 3)
    (other : r = if !b then 2 else 3) (prog : Progress h j s t c d) (same : d j = c j)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r) xs ys) :
    ∃ ps ends qs peer, SlotBank (childLayout h) l p t b j (c j) xs ps ends ∧
      SlotBank (childLayout h) l p t (!b) r (c r) ys qs peer ∧
      (∀ k q, ends k ≠ peer q) ∧
      (∀ k, ∀ x ∈ ps k, Allocated ((childLayout h).used d) t
        (top (PathWire.owner (PathWire.profile p))) x) ∧
      (∀ k, ∀ x ∈ qs k, Allocated ((childLayout h).used d) t
        (top (PathWire.owner (PathWire.profile p))) x) := by
  have peerCount := prog.prior r (by rw [side,other]; cases b <;> decide)
    (by rw [side,other]; cases b <;> decide)
  obtain ⟨ps,ends,qs,peer,left,right,apart⟩ := banks
  obtain ⟨a,ac⟩ := slotFrame left side prog.heap f same (sideHeight side height)
  obtain ⟨b',bc⟩ := slotFrame right other prog.heap f peerCount (sideHeight other height)
  rw [same] at a
  rw [peerCount] at b'
  rw [← sideHeight side height] at ac
  rw [← sideHeight other height] at bc
  exact ⟨ps,ends,qs,peer,a,b',apart,ac,bc⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
