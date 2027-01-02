import SignLogCapChildPaused2752
import SignLogCapChildFinishDeep2752
import SignLogCapChildLists2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Lazy (ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

theorem Frames.resume (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (paused : Paused h lists v s c j)
    (eq : lists j = ((disc (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1))
      (stopStep (lists (2*j)) (lists (2*j+1)))).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < (lists j).length)
    (left : Lazy.LabelList v (2*j) (lists (2*j)))
    (right : Lazy.LabelList v (2*j+1) (lists (2*j+1)))
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    (∃ t x zs, Prefix SignerLog.image g ownerStop s t 18 ∧ t.pc = l.seek ∧
      t.getReg .x4 = framePtr (2*j) ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧ ChildReady t ∧ Frozen entry t ∧
      CacheOK g entry t ∧ Frames h t c v ∧ TopSeek.Kept s t ∧
      c j = 0 ∧ c (2*j) = 0 ∧ c (2*j+1) = 0 ∧
      (word t (framePtr j) 24).toNat = 0 ∧ word t (framePtr j) 28 = 0 ∧
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) 0 x zs ∧
      ScanSuffix v j 0 0 x zs) ∨
    (∃ t n k x zs, Prefix SignerLog.image g ownerStop s t 15 ∧
      AtRow (siteHeight l) s t j n k ∧ (word s (framePtr j) 24).toNat = n ∧
      c (drawIndex j n) = n/2+1 ∧ c (peerIndex j n) = count n ∧
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs ∧
      ScanSuffix v j n k x zs ∧ SavedIndex (childLayout h) s j n k) := by
  have len := live
  rw [eq,List.length_map,List.length_take] at len
  have room := (lt_min_iff.mp len).1
  rcases paused with ⟨zero,step,cur,draw,other⟩|⟨_,n,k,x,zs,saved,draw,other,_,suffix,next⟩
  · have small : (word s (framePtr j) 24).toNat = 0 := by rw [step]; rfl
    obtain ⟨t,run,next,node,r,m,f,rt,ft,ct,frames,keep⟩ :=
      a.seekFresh lo hi root mode clear pc ptr small cur room ready fr cache
    have below := (lt_min_iff.mp len).2
    have positive : 0 < emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j+1) := by
      have bound := le_disc_emitHalfStep _ _ _ (m := c j+1) below
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad] at bound
      change c j+1 ≤ 0 at bound
      omega
    obtain ⟨x,zs,batch,suffix⟩ := ScanSuffix.fresh left right below
      (by rw [zero,emitHalfStep_zero]) positive
    left
    refine ⟨t,x,zs,run,next,node,r,m,f,rt,ft,ct,frames,keep,zero,draw,other,?_,?_,batch,suffix⟩
    · rw [word,MachineState.getMem,keep.mem]; exact small
    · rw [word,MachineState.getMem,keep.mem]; exact cur
  · obtain ⟨t,run,row⟩ := a.seekSaved (g := g) lo hi root mode pc ptr saved draw other suffix room
    exact .inr ⟨t,n,k,x,zs,run,row,saved.step,draw,other,next live,suffix,saved⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

structure Reached (l : OwnerOffer.Tree) (h : Height) (lists : Nat → List RowLabel)
    (v : Nat → Nat → RowLabel) (s t : MachineState) (c : Nat → Nat)
    (j n k : Nat) (x : RowLabel) (zs : List RowLabel) : Prop where
  frames : Frames h s c v
  row : AtRow (siteHeight l) s t j n k
  data : ScanData (childLayout h) c (remaining h) (parentMod h) v s j n k
    (rowTag h j) (remaining h j - 1) x zs
  batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs

theorem Frames.returnRow (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (pc : s.pc = TopSeek.loc l.seek 18) (ptr : s.getReg .x4 = framePtr (drawIndex j n))
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n 0 x zs)
    (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs) (g : Hash) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 6 ∧ Reached l h lists v s t c j n 0 x zs := by
  obtain ⟨t,run,row⟩ := a.back (g := g) lo hi root mode pc ptr step
  exact ⟨t,run,a,row,a.scanData lo hi root mode step draw other suffix,batch⟩

theorem Frames.restartRow (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (paused : Paused h lists v s c j) (asked : 0 < c j)
    (model : Successful h g entry pos lists v) (live : c j < (lists j).length)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    ∃ t n k x zs, Prefix SignerLog.image g ownerStop s t 15 ∧
      Reached l h lists v s t c j n k x zs := by
  rcases a.resume lo hi root mode clear pc ptr paused (model.join j lo hi) live
    (model.labels _ (by omega) (by omega)) (model.labels _ (by omega) (by omega)) ready fr cache with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,zero,_⟩|⟨t,n,k,x,zs,run,row,step,draw,peer,batch,suffix,_⟩
  · omega
  · exact ⟨t,n,k,x,zs,run,a,row,a.scanData lo hi root mode step draw peer suffix,batch⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Frozen)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Key)

theorem Ready.childReady (a : Ready h s t) (stack : s.getReg .x2 = 0x18d0)
    (pos : s.getReg .x11 = s.getMem 4320) : ChildReady t := by
  have copy := a.frame 4320 (by unfold OutsideTree; decide) (by unfold Beyond; decide)
  have packet := a.packet
  simp only [ports,Prod.mk.injEq] at packet
  exact ⟨a.stack.trans stack,a.seek.radix,packet.1,packet.2.1,packet.2.2.1,packet.2.2.2,
    a.posCopy.trans (pos.trans copy.symm),a.position.trans (pos.trans copy.symm)⟩

theorem Ready.flag (a : Ready h s t) (key : Key) :
    t.getMem (key.addr+56) = s.getMem (key.addr+56) := by
  have lo := key.slot.1
  have hi := key.slot.2.1
  have off : (56 : Word).toNat = 56 := rfl
  have addr : (key.addr+56).toNat = key.addr.toNat+56 := BitVec.toNat_add_of_lt (by omega)
  apply a.frame
  · refine ⟨?_,.inl (by omega),.inl (by omega)⟩
    intro eq
    rw [eq] at addr
    change 0x2008 = _ at addr
    omega
  · exact .inl (by omega)

theorem installedStart (pc : s.pc = h.entry) (stack : s.getReg .x2 = 0x18d0)
    (position : s.getReg .x11 = s.getMem 4320) (lists : Nat → List RowLabel)
    (v : Nat → Nat → RowLabel) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧
      t.pc = h.seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧ t.getReg .x3 = 0x100000 ∧
      t.getMem 0x2008 = s.getMem 4320 ∧ ChildReady t ∧ Frozen t t ∧
      Frames h t (fun _ => 0) v ∧
      (∀ j, 2 ≤ j → j < h.count → Paused h lists v t (fun _ => 0) j) ∧ Ready h s t := by
  obtain ⟨t,run,a⟩ := install pc
  exact ⟨t,run,a.seek.pc,a.seek.node,a.seek.root,a.seek.pass,a.seek.twin,a.seek.ctrl,
    a.posCopy.trans position,a.childReady stack position,fun _ _ => rfl,
    a.frames pc run,fun _ => a.paused,a⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

def Waiting (h : Height) (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (s : MachineState) (c : Nat → Nat) :=
  ∀ i, 2 ≤ i → i < h.count → D i → Paused h lists v s c i

structure Demand (D : Nat → Prop) (j : Nat) : Prop where
  below : ∀ i, j ≤ i → D i
  parent : ∀ i, 2 ≤ i → D i → 2*i ≠ j ∧ 2*i+1 ≠ j

def suspend (D : Nat → Prop) (j i : Nat) := D i ∧ i ≠ j

theorem Demand.child (a : Demand D j) (lo : 2 ≤ j) (n : Nat) :
    Demand (suspend D j) (drawIndex j n) := by
  unfold drawIndex
  refine ⟨fun i hi => ⟨a.below i (by omega),by omega⟩,?_⟩
  rintro i _ ⟨_,ne⟩
  omega

theorem Waiting.hide (a : Waiting h lists v D s c) (j : Nat) :
    Waiting h lists v (suspend D j) s c :=
  fun i lo hi di => a i lo hi di.1

theorem Waiting.same (a : Waiting h lists v D s c)
    (keep : ∀ i, 2 ≤ i → i < h.count → D i →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    Waiting h lists v D t c :=
  fun i lo hi di => (a i lo hi di).move (keep i lo hi di) rfl rfl rfl

theorem Waiting.complete (a : Waiting h lists v (suspend D j) s c) (w : Demand D j)
    (keep : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24))
    (saved : j < h.count → Paused h lists v t (bump c j) j) :
    Waiting h lists v D t (bump c j) := by
  intro i lo hi di
  by_cases same : i = j
  · subst i
    exact saved hi
  obtain ⟨left,right⟩ := w.parent i lo di
  exact (a i lo hi ⟨di,same⟩).move (keep i lo hi same)
    (by simp [bump,same]) (by simp [bump,left]) (by simp [bump,right])

theorem cursorApart (ix : i < 128) (jx : j < 128) (ne : i ≠ j) :
    framePtr i + 24 ≠ framePtr j ∧ framePtr i + 24 ≠ framePtr j + 24 := by
  have fi := Lazy.frame_nat ix
  have fj := Lazy.frame_nat jx
  have off : (24 : Word).toNat = 24 := rfl
  have a := BitVec.toNat_add_of_lt (show (framePtr i).toNat + (24 : Word).toNat < 2^64 by omega)
  have b := BitVec.toNat_add_of_lt (show (framePtr j).toNat + (24 : Word).toNat < 2^64 by omega)
  constructor <;> intro eq <;> rw [eq] at a <;> omega

theorem Waiting.cursor (a : Waiting h lists v (suspend D j) s c) (jx : j < 128)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Waiting h lists v (suspend D j) t c := by
  have := (Heap.width h).2
  exact a.same (fun i _ hi di => mem _ (cursorApart (by omega : i < 128) jx di.2).2)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

structure Running (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (s : MachineState) (c : Nat → Nat) : Prop where
  frames : Frames h s c v
  paused : Waiting h lists v D s c
  ready : ChildReady s
  frozen : Frozen entry s
  cache : CacheOK g entry s
  root : s.getReg .x6 = 0x101040
  mode : s.getReg .x7 = 0
  clear : s.getReg .x26 = 0

structure Inputs (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) : Prop where
  listsOK : Successful h g entry (entry.getMem 4320) lists v
  choices : Signer.OwnerMenu.Choices entry
  depth : entry.getMem 4376 = h.value
  table : Menu.Table entry
  degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7

structure Progress (h : Height) (j : Nat) (s t : MachineState) (c b : Nat → Nat) : Prop where
  ctrl : ControlMemory s t
  x3 : t.getReg .x3 = s.getReg .x3
  heap : HeapKeep h c s t
  inc : ∀ i, c i ≤ b i
  prior : ∀ i, i < 2*j → i ≠ j → b i = c i
  cursor : ∀ i, i < j → t.getMem (framePtr i+24) = s.getMem (framePtr i+24)

theorem Progress.trans (a : Progress h j s t c b) (w : Progress h j t u b d) :
    Progress h j s u c d :=
  ⟨fun z hz => (w.ctrl z hz).trans (a.ctrl z hz),w.x3.trans a.x3,a.heap.trans w.heap a.inc,
    fun i => (a.inc i).trans (w.inc i),
    fun i hi ne => (w.prior i hi ne).trans (a.prior i hi ne),
    fun i hi => (w.cursor i hi).trans (a.cursor i hi)⟩

theorem Progress.parent (a : Progress h i s t c b) (lo : 2*j ≤ i) :
    Progress h j s t c b :=
  ⟨a.ctrl,a.x3,a.heap,a.inc,fun k hk _ => a.prior k (by omega) (by omega),
    fun k hk => a.cursor k (by omega)⟩

theorem Progress.cursorOnly (jx : j < 128) (ctrl : ControlMemory s t)
    (x3 : t.getReg .x3 = s.getReg .x3)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Progress h j s t c c :=
  ⟨ctrl,x3,HeapKeep.cursor jx mem,fun _ => le_rfl,fun _ _ _ => rfl,
    fun i hi => mem _ (cursorApart (by omega : i < 128) jx (by omega)).2⟩

theorem Progress.complete (ctrl : ControlMemory s t)
    (x3 : t.getReg .x3 = s.getReg .x3) (heap : HeapKeep h c s t)
    (mem : ∀ i, i < j → t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    Progress h j s t c (bump c j) :=
  ⟨ctrl,x3,heap,fun _ => Nat.le_add_right _ _,fun _ _ ne => by simp [bump,ne],mem⟩

theorem Running.position (a : Running h g entry lists v D s c) :
    s.getMem 0x2008 = entry.getMem 4320 :=
  a.ready.packet.trans (a.frozen 4320 (.inl (by decide)))
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
