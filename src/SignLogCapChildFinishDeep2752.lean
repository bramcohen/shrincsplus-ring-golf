import SignLogCapChildFrameScan2752
import SignLogCapChildFramesDeep2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)
open Lazy (ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

theorem innerDepth (lo : 2 ≤ j) (hi : j < h.count) :
    j.log2 < h.value.toNat ∧ 2^j.log2 ≤ j ∧ j < 2*2^j.log2 := by
  have first := Nat.log2_self_le (by omega : j ≠ 0)
  have last := ((Nat.log2_eq_iff (by omega : j ≠ 0)).mp rfl).2
  rw [pow_succ,Nat.mul_comm] at last
  refine ⟨?_,first,last⟩
  by_contra! bad
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  unfold Height.count at hi
  omega

theorem Frames.hit (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < result.length) (head : zs.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s)
    (position : s.getMem 0x2008 = pos) :
    ∃ u r, r < zs.length ∧ Prefix SignerLog.image g ownerStop t u (4*r+22) ∧
      u.pc = TopSeek.loc l.seek 90 ∧ u.getReg .x4 = framePtr j ∧
      u.getReg .x6 = 0x101040 ∧ u.getReg .x7 = 0 ∧ u.getReg .x26 = 0 ∧ u.getReg .x3 = s.getReg .x3 ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK g entry u ∧ ControlMemory s u ∧
      Frames h u c v ∧ SavedIndex (childLayout h) u j n (k+r+1) ∧
      Held ((childLayout h).used c) u (remaining h j-1) (u.getReg .x17) ∧
      Held ((childLayout h).used c) u (remaining h j-1) (u.getReg .x18) ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (g (request u)) = result[c j] ∧
      emitHalfStep (sameTag m) us vs (c j+1) = n+1 ∧
      ScanSuffix v j n (k+r+1) x (zs.drop (r+1)) ∧
      (c j+1 < result.length → Batch m us vs (c j+1) n x (zs.drop (r+1))) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) := by
  have row := a.scanData lo hi root mode step draw other suffix
  rw [modEq] at row
  obtain ⟨height,first,last⟩ := innerDepth lo hi
  obtain ⟨u,r,hr,_,run,pc,node,index,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,_,tail,next⟩ :=
    row.hit atRow g batch eq live head ready fr cache (a.fields.header _ _ height first last) position
  exact ⟨u,r,hr,run,pc,node,(regs _ (by decide)).trans root,(regs _ (by decide)).trans mode,
    (regs _ (by decide)).trans clear,regs .x3 (by decide),ru,fu,cu,ctrl,a.cursor lo (by omega) mem,
    row.save index cur,left,right,reply,atStep,tail,next,mem⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

structure HeapKeep (h : Height) (c : Nat → Nat) (s t : MachineState) : Prop where
  bank : ∀ z : Word, 0x104000 ≤ z.toNat → z.toNat < (childLayout h).base 4 → t.getMem z = s.getMem z
  records : ∀ p, (childLayout h).used c p → ∀ off : Word, off.toNat < 32 →
    t.getMem (p+off) = s.getMem (p+off)

variable {u : MachineState} {p : Word} {c' : Nat → Nat}

theorem HeapKeep.trans (a : HeapKeep h c s t) (b : HeapKeep h c' t u)
    (inc : ∀ k, c k ≤ c' k) : HeapKeep h c s u := by
  refine ⟨fun z lo hi => (b.bank z lo hi).trans (a.bank z lo hi),?_⟩
  intro p hp off lt
  refine (b.records p ?_ off lt).trans (a.records p hp off lt)
  obtain ⟨k,r,lo,live,room,pos⟩ := hp
  exact ⟨k,r,lo,live.trans_le (inc k),room,pos⟩

theorem HeapKeep.cursor (hi : j < 128) (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    HeapKeep h c s t := by
  have keep (z : Word) (lo : 0x104000 ≤ z.toNat) : t.getMem z = s.getMem z := by
    apply mem
    intro eq
    have ptr := Lazy.frame_nat hi
    have off : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at lo
    omega
  refine ⟨fun z lo _ => keep z lo,?_⟩
  intro x hx off lt
  have valid := ((childLayout h).used_pool c).entry x hx
  have bound := valid.2.1
  apply keep
  rw [BitVec.toNat_add_of_lt (by omega)]
  exact le_trans valid.1 (Nat.le_add_right _ _)

theorem HeapKeep.append (lo : 4 ≤ j) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (room : c j < (childLayout h).cap j)
    (pos : p.toNat = (childLayout h).slot j (c j)) (write : ExtensionMemory s t p) :
    HeapKeep h c s t := by
  have bound : (s.getReg .x4).toNat < 0x104000 := by rw [ptr,Lazy.frame_nat hi]; omega
  refine ⟨?_,fun x hx => write.old bound (((childLayout h).used_pool c).entry x hx)
    ((childLayout h).margins (by omega) room pos x hx)⟩
  intro z low high
  have base : (childLayout h).base 4 ≤ (childLayout h).base j := by
    rcases lo.eq_or_lt with e|lt
    · rw [e]
    · have := (childLayout h).ordered (by decide : 2 ≤ 4) lt
      omega
  unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at pos
  exact write z (by omega) (by intro eq; rw [eq] at low; omega) (.inl (by omega))
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Lazy (ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

theorem Frames.finishDeep (a : Frames h s c v) (deep : 4 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < result.length) (head : zs.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s)
    (position : s.getMem 0x2008 = pos)
    (choices : Signer.OwnerMenu.Choices entry) (ok : result.Nodup)
    (labels : ∀ q (hq : q < result.length), v j q = result[q]) :
    ∃ w r cost, r < zs.length ∧ cost ≤ 4*r+7*c j+77 ∧
      Prefix SignerLog.image g ownerStop t w cost ∧
      w.pc = TopSeek.loc l.seek 18 ∧ w.getReg .x4 = framePtr j ∧
      w.getReg .x6 = 0x101040 ∧ w.getReg .x7 = 0 ∧ w.getReg .x26 = 0 ∧ w.getReg .x3 = s.getReg .x3 ∧
      ChildReady w ∧ Frozen entry w ∧ CacheOK g entry w ∧ ControlMemory s w ∧
      Frames h w (bump c j) v ∧ SavedIndex (childLayout h) w j n (k+r+1) ∧
      emitHalfStep (sameTag m) us vs (c j+1) = n+1 ∧
      ScanSuffix v j n (k+r+1) x (zs.drop (r+1)) ∧
      (c j+1 < result.length → Batch m us vs (c j+1) n x (zs.drop (r+1))) ∧
      HeapKeep h c s w ∧
      (∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x103000 →
        z ≠ framePtr j → z ≠ framePtr j+24 → w.getMem z = s.getMem z) := by
  have lo : 2 ≤ j := by omega
  obtain ⟨u,r,hr,run,pc,node,rootU,modeU,clearU,x3u,ru,fu,cu,ctrl,frames,saved,
      left,right,reply,atStep,tail,next,mem⟩ :=
    a.hit lo hi root mode clear step draw other suffix atRow modEq batch eq live head
      ready fr cache position
  have cap : result.length ≤ (childLayout h).cap j := by
    rw [eq,List.length_map,List.length_take]
    exact min_le_left _ _
  have height : remaining h j = remaining h j - 1 + 1 := by
    have d := (innerDepth lo hi).1
    unfold remaining
    omega
  obtain ⟨w,cost,bound,path,returnPC,rwReady,here,md,rw6,x3w,flag,cw,fw,control,data,write⟩ :=
    frames.deep deep hi pc node rootU modeU ru clearU cu fu choices left right
      height ok live cap labels reply
  have posEq : (TopHash.slot u).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq node).trans (frames.placed.window lo (by omega)).endEq
  have valid := (childLayout h).pool.entry _ ⟨j,c j,lo,lt_of_lt_of_le live cap,posEq⟩
  have size := (Heap.width h).2
  refine ⟨w,r,_,hr,?_,run.trans path,returnPC,here,rw6,md,flag,x3w.trans x3u,rwReady,fw,cw,
    fun z hz => (control z hz).trans (ctrl z hz),data,
    saved.append (by omega) node valid write,atStep,tail,next,
    (HeapKeep.cursor (by omega) mem).trans
      (HeapKeep.append deep (by omega) node (lt_of_lt_of_le live cap) posEq write) (fun _ => le_rfl),?_⟩
  · omega
  · intro z low high ne gap
    exact (write.frames valid z (by omega) (by omega) (by rw [node]; exact ne)).trans (mem z gap)
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
