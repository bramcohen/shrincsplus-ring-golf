import SignLogCapChildFrameScan2752
import SignLogCapChildFramesDeep2752
import SignLogCapChildSpent2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Lazy (ScanSuffix count AtRow siteHeight Batch sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

theorem Frames.miss (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (empty : zs.filter (sameTag m x) = []) (room : c j < (childLayout h).cap j)
    (left : Lazy.LabelList v (2*j) us) (right : Lazy.LabelList v (2*j+1) vs)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    ∃ u, Prefix SignerLog.image g ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (drawIndex j (n+1)) ∧
      u.getReg .x6 = 0x101040 ∧ u.getReg .x7 = 0 ∧ u.getReg .x26 = 0 ∧ u.getReg .x3 = s.getReg .x3 ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK g entry u ∧ ControlMemory s u ∧
      Frames h u c v ∧ (word u (framePtr j) 24).toNat = n+1 ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      c (drawIndex j (n+1)) = (n+1)/2 ∧ c (peerIndex j (n+1)) = count (n+1) ∧
      ∃ x' ys, Batch m us vs (c j) (n+1) x' ys ∧ ScanSuffix v j (n+1) 0 x' ys := by
  have row := a.scanData lo hi root mode step draw other suffix
  rw [modEq] at row
  have high : j < 2*h.count := by omega
  obtain ⟨u,run,pc,node,index,cur,mem,regs,_,next⟩ :=
    row.miss atRow g batch empty (a.placed.window lo high) room left right
  have bound := (Heap.width h).2
  have addr := Lazy.frame_nat (j := j) (by omega)
  have keep (z : Word) (hz : z.toNat ≤ 0x100010 ∨ 0x104000 ≤ z.toNat) :
      u.getMem z = s.getMem z := by
    apply mem
    intro e
    have off : (24 : Word).toNat = 24 := rfl
    rw [e,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  have fixed : Alias29.U2752.LogHeads.Bucket.Site.Fixed s u := by
    intro z hz
    unfold Alias29.U2752.LogHeads.Bucket.Site.fixedAddr at hz
    exact keep z (by omega)
  have small := row.row.small
  refine ⟨u,run,pc,node,(regs _ (by decide)).trans root,(regs _ (by decide)).trans mode,
    (regs _ (by decide)).trans clear,regs .x3 (by decide),
    Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.readyStep ready regs (fun z hz => keep z (by omega)),
    fun z hz => (keep z (by omega)).trans (fr z hz),?_,?_,a.cursor lo high mem,?_,cur,mem,?_,?_,next⟩
  · exact (Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.frameSilent
      (fixed.framePool ((childLayout h).used_pool c))).cache cache
  · intro z hz
    exact keep z (by rcases hz with h|h|h|h|rfl|rfl <;> first | decide | omega)
  · rw [index,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [show drawIndex j (n+1) = peerIndex j n by unfold drawIndex peerIndex; omega,other]
    rfl
  · rw [show peerIndex j (n+1) = drawIndex j n by unfold drawIndex peerIndex; omega,draw]
    unfold count
    omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}



theorem spent_tip (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (mem : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + (2800 + 7*c j) := by
  have low : 4 ≤ h.count := by cases h <;> decide
  have deep : 4 ≤ j := by omega
  apply spent_change (by omega) hi (fun i ne => by simp [bump,ne]) mem
  simp only [costAt,bump,if_true,if_neg (Nat.not_lt.mpr leaf),if_pos deep,
    Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

theorem spent_miss (lo : 2 ≤ j) (hi : j < h.count)
    (prior : tested h s j = completedBatches n + k) (seen : k ≤ count n)
    (step : (word t (framePtr j) 24).toNat = n+1) (empty : word t (framePtr j) 28 = 0)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    spent h t c = spent h s c + 4*(count n-k) := by
  have := (Heap.width h).2
  refine spent_change lo (by omega) (fun _ _ => rfl)
    (fun i _ lt ne => mem _ (cursorApart (by omega : i < 128) (by omega) ne).2) ?_
  simp only [costAt,if_pos hi,prior,tested_zero (h := h) step empty,completedBatches_next]
  omega

theorem spent_join {r : Nat} (deep : 4 ≤ j) (hi : j < h.count)
    (prior : tested h s j = completedBatches n + k)
    (after : tested h t j = completedBatches n + (k+r+1))
    (mem : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + (800 + 7*c j + 4*(r+1)) := by
  refine spent_change (by omega) (by omega) (fun i ne => by simp [bump,ne]) mem ?_
  simp only [costAt,bump,if_true,if_pos hi,if_pos deep,prior,after,
    Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

theorem Frames.tested (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (saved : SavedIndex (childLayout h) s j n k)
    (peer : c (peerIndex j n) = count n) (seen : k ≤ count n) :
    tested h s j = completedBatches n + k := by
  have low : 2 ≤ peerIndex j n := by unfold peerIndex; omega
  have high : peerIndex j n < 2*h.count := by unfold peerIndex; omega
  exact tested_saved saved (a.placed.window low high).endEq (peer.symm ▸ seen)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open OwnerMatched (request)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

structure Extended (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (j : Nat) (s t : MachineState) (c b : Nat → Nat) : Prop where
  run : Running h g entry lists v D t b
  pc : t.pc = TopSeek.loc l.seek 18
  ptr : t.getReg .x4 = framePtr j
  progress : Progress h j s t c b
  added : b j = c j+1

def Request (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (j : Nat) :=
  ∀ {D s c}, Demand D j → Running h g entry lists v D s c →
    s.pc = l.seek → s.getReg .x4 = framePtr j → c j < (lists j).length →
    ∃ t b r, Prefix SignerLog.image g ownerStop s t r ∧
      Extended l h g entry lists v D j s t c b ∧ spent h s c + r + 100 ≤ spent h t b

theorem cursorBounds (ix : i < 128) :
    0x101000 ≤ (framePtr i+24).toNat ∧ (framePtr i+24).toNat < 0x103000 := by
  have p := Lazy.frame_nat ix
  have off : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Inputs.leafRequest (a : Inputs h g entry lists v) (l : OwnerOffer.Tree)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) : Request l h g entry lists v j := by
  intro D s c w run pc ptr live
  have lo : 4 ≤ j := le_trans (by cases h <;> decide : 4 ≤ h.count) leaf
  have low : 2 ≤ j := by omega
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have cap := a.listsOK.cap j low hi
  have room := lt_of_lt_of_le live cap
  obtain ⟨t,k,cost,path,next,ready,node,mode,root,x3,clear,cache,fr,ctrl,frames,writes⟩ :=
    run.frames.seekTip leaf hi pc ptr run.root run.mode run.ready run.clear run.cache
      run.frozen a.choices a.depth a.table a.degree (a.listsOK.nodup j low hi) live cap
      (a.listsOK.atIndex low hi) (a.listsOK.request run.frames leaf hi run.frozen live)
  have range := (childLayout h).range low room
  have pos : (Signer.OwnerTip.w ((childLayout h).slot j (c j))).toNat =
      (childLayout h).slot j (c j) := by
    rw [Signer.OwnerTip.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have keep (i : Nat) (ix : i < 128) (ne : i ≠ j) :
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24) := by
    have span := cursorBounds ix
    exact writes _ (by omega) (by rw [ptr]; exact (cursorApart ix small ne).1) (.inl (by omega))
  have mem (i : Nat) (_ : 2 ≤ i) (lt : i < h.count) (ne : i ≠ j) :=
    keep i (by omega) ne
  have wait := (run.paused.hide j).complete w mem (fun lt => False.elim (by omega))
  have heap := HeapKeep.append lo small ptr room pos writes
  have prog := Progress.complete (j := j) ctrl x3 heap (fun i lt => keep i (by omega) (by omega))
  refine ⟨t,bump c j,k,path,⟨⟨frames,wait,ready,fr,cache,root,mode,clear⟩,next,node,prog,
    by simp [bump]⟩,?_⟩
  rw [spent_tip leaf hi mem]
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (ScanSuffix count Batch)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (stopStep)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_le)

structure Visiting (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (D : Nat → Prop)
    (j : Nat) (s t : MachineState) (c : Nat → Nat) (n k : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  run : Running h g entry lists v (suspend D j) s c
  here : Reached l h lists v s t c j n k x zs
  tests : tested h s j = completedBatches n + k

def Children (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (j : Nat) :=
  ∀ i, 2*j ≤ i → i < 2*j+2 → Request l h g entry lists v i

theorem drawLive (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) m n x zs) :
    n/2 < (lists (drawIndex j n)).length := by
  have below := batch.active.trans_le (emitHalfStep_le _ _ _ _)
  unfold stopStep at below
  unfold drawIndex
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with even|odd
  · rw [even,Nat.add_zero]; omega
  · rw [odd]; omega

theorem Children.draw (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (run : Running h g entry lists v (suspend D j) s c)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr (drawIndex j n))
    (step : (word s (framePtr j) 24).toNat = n) (zero : word s (framePtr j) 28 = 0)
    (draw : c (drawIndex j n) = n/2) (other : c (peerIndex j n) = count n)
    (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs)
    (suffix : ScanSuffix v j n 0 x zs) :
    ∃ t u b r, Prefix SignerLog.image g ownerStop s u r ∧
      Visiting l h g entry lists v D j t u b n 0 x zs ∧
      Progress h j s t c b ∧ b j = c j ∧ spent h s c + r + 42 ≤ spent h t b := by
  have low : 2*j ≤ drawIndex j n := by unfold drawIndex; omega
  have high : drawIndex j n < 2*j+2 := by unfold drawIndex; omega
  obtain ⟨t,b,r,path,done,cost⟩ :=
    children _ low high (w.child lo n) run pc ptr (draw.symm ▸ drawLive batch)
  have prog := done.progress
  have parent : b j = c j := prog.prior j (by omega) (by omega)
  have drawn : b (drawIndex j n) = n/2+1 := done.added.trans (congrArg (·+1) draw)
  have peer : b (peerIndex j n) = count n := by
    have ne : peerIndex j n ≠ drawIndex j n := by unfold peerIndex drawIndex; omega
    exact (prog.prior _ (by unfold peerIndex; omega) ne).trans other
  have same := prog.cursor j (by omega)
  have index : (word t (framePtr j) 24).toNat = n := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact step
  rw [← parent] at batch
  obtain ⟨u,back,reached⟩ := done.run.frames.returnRow lo hi done.run.root done.run.mode
    done.pc done.ptr index drawn peer suffix batch g
  refine ⟨t,u,b,_,path.trans back,⟨done.run,reached,?_⟩,prog.parent low,parent,by omega⟩
  rw [tested_same same,tested_zero step zero,Nat.add_zero]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

theorem Visiting.next (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) (empty : zs.filter (sameTag (rowTag h j) x) = []) :
    ∃ u z b r y ys, Prefix SignerLog.image g ownerStop t z r ∧
      Visiting l h g entry lists v D j u z b (n+1) 0 y ys ∧
      Progress h j s u c b ∧ b j = c j ∧ spent h s c + r ≤ spent h u b := by
  have run := visit.run
  have data := visit.here.data
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have room := live.trans_le (a.listsOK.cap j lo (by omega))
  obtain ⟨u,path,pc,ptr,root,mode,clear,x3,ready,fr,cache,ctrl,frames,step,zero,
      mem,draw,other,y,ys,batch,suffix⟩ :=
    run.frames.miss lo hi run.root run.mode run.clear data.step data.drawnCount data.peerCount
      data.suffix visit.here.row rfl visit.here.batch empty room (a.listsOK.labels _ (by omega) (by omega))
      (a.listsOK.labels _ (by omega) (by omega)) run.ready run.frozen run.cache
  have state : Running h g entry lists v (suspend D j) u c :=
    ⟨frames,run.paused.cursor small mem,ready,fr,cache,root,mode,clear⟩
  obtain ⟨p,z,b,r,back,next,prog,same,cost⟩ :=
    children.draw lo hi w state pc ptr step zero draw other batch suffix
  have before : Progress h j s u c c := Progress.cursorOnly small ctrl x3 mem
  have price := spent_miss (c := c) lo hi visit.tests data.suffix.seen step zero mem
  exact ⟨p,z,b,_,y,ys,path.trans back,next,before.trans prog,same,by omega⟩

def MatchRow (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (j : Nat) (s t : MachineState) (c : Nat → Nat) (extra : Nat) :=
  ∃ u z b r n k x zs y rest, Prefix SignerLog.image g ownerStop t z r ∧
    Visiting l h g entry lists v D j u z b n k x zs ∧
    Progress h j s u c b ∧ b j = c j ∧ spent h s c + r ≤ spent h u b + extra ∧
    zs.filter (sameTag (rowTag h j) x) = y :: rest

theorem Visiting.find (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) (fuel : Nat)
    (bound : emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j+1) ≤ n+fuel) :
    MatchRow l h g entry lists v D j s t c 0 := by
  induction fuel generalizing n k x zs s t c with
  | zero =>
    have := visit.here.batch.active
    omega
  | succ fuel ih =>
    cases head : zs.filter (sameTag (rowTag h j) x) with
    | nil =>
      obtain ⟨u,z,b,r,y,ys,path,next,prog,same,cost⟩ :=
        visit.next a children lo hi w live head
      obtain ⟨p,q,d,f,m,k',x',zs',y',rest',back,last,moved,eq,price,hit⟩ :=
        ih next (by rw [same]; exact live) (by rw [same]; omega)
      exact ⟨p,q,d,_,m,k',x',zs',y',rest',path.trans back,last,prog.trans moved,
        eq.trans same,by omega,hit⟩
    | cons y rest =>
      have small : j < 128 := by have := (Heap.width h).2; omega
      have prog : Progress h j s s c c :=
        Progress.cursorOnly small (fun _ _ => rfl) rfl (fun _ _ => rfl)
      exact ⟨s,t,c,0,n,k,x,zs,y,rest,.refl,visit,prog,rfl,le_rfl,head⟩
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

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

theorem Progress.unchanged (same : TopSeek.Kept s t) (small : j < 128) :
    Progress h j s t c c ∧ spent h s c = spent h t c := by
  refine ⟨Progress.cursorOnly small (fun z _ => congrFun same.mem z)
    (same.regs _ (by decide)) (fun z _ => congrFun same.mem z),?_⟩
  unfold spent
  apply Finset.sum_congr rfl
  intro i _
  simp only [costAt,tested_same (h := h)
    (show t.getMem (framePtr i+24) = s.getMem (framePtr i+24) from congrFun same.mem _)]

theorem Visiting.finish (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) :
    MatchRow l h g entry lists v D j s t c 0 :=
  visit.find a children lo hi w live _ (Nat.le_add_left _ _)

theorem Running.find (run : Running h g entry lists v D s c)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (live : c j < (lists j).length) :
    MatchRow l h g entry lists v D j s s c 18 := by
  have small : j < 128 := by have := (Heap.width h).2; omega
  have paused := run.paused j lo hi (w.below j le_rfl)
  rcases run.frames.resume lo hi run.root run.mode run.clear pc ptr paused
    (a.listsOK.join j lo hi) live (a.listsOK.labels _ (by omega) (by omega))
    (a.listsOK.labels _ (by omega) (by omega)) run.ready run.frozen run.cache with
    ⟨t,x,zs,path,next,node,root,mode,clear,ready,fr,cache,frames,keep,_,draw,peer,step,zero,batch,suffix⟩|
    ⟨t,n,k,x,zs,path,row,step,draw,peer,batch,suffix,saved⟩
  · have state : Running h g entry lists v (suspend D j) t c :=
      ⟨frames,(run.paused.hide j).same (fun i _ _ _ => congrFun keep.mem _),ready,fr,cache,root,mode,clear⟩
    obtain ⟨u,z,b,r,back,visit,prog,same,cost⟩ :=
      children.draw (n := 0) lo hi w state next (by simpa [drawIndex] using node) step zero
        (by simpa [drawIndex] using draw) (by simpa [peerIndex,count] using peer) batch suffix
    obtain ⟨p,q,d,f,n,k,x',zs',y,rest,walk,last,moved,eq,price,hit⟩ :=
      visit.finish a children lo hi w (by rw [same]; exact live)
    obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep small
    exact ⟨p,q,d,_,n,k,x',zs',y,rest,(path.trans back).trans walk,last,
      (first.trans prog).trans moved,eq.trans same,by omega,hit⟩
  · have state : Running h g entry lists v (suspend D j) s c :=
      ⟨run.frames,run.paused.hide j,run.ready,run.frozen,run.cache,run.root,run.mode,run.clear⟩
    have visit : Visiting l h g entry lists v D j s t c n k x zs :=
      ⟨state,⟨run.frames,row,run.frames.scanData lo hi run.root run.mode step draw peer suffix,batch⟩,
        run.frames.tested lo hi saved peer suffix.seen⟩
    obtain ⟨p,q,d,f,n',k',x',zs',y,rest,walk,last,moved,eq,price,hit⟩ :=
      visit.finish a children lo hi w live
    exact ⟨p,q,d,_,n',k',x',zs',y,rest,path.trans walk,last,moved,eq,by omega,hit⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
