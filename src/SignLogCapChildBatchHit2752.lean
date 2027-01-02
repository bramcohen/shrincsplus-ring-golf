import SignLogCapChildFilter2752
import SignLogCapChildBatchNext2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option maxHeartbeats 2000000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (word)
variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

theorem AtRow.filteredMiss (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (empty : ys.filter (sameTag m x) = []) (room : openAt s j) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (source j (n+1)) ∧
      word u (framePtr j) 24 = atByte (n+1) ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u := by
  obtain ⟨v,run,pc,row,step,cur⟩ := a.logMiss b h deep (tags.exhausted empty)
  have keep (z : Word) (hz : z ≠ framePtr j+24) : v.getMem z = s.getMem z :=
    (row.keep z (by rw [TopSeek.stateAddr,a.ptr]; exact hz)).trans (congrFun a.mem z)
  have early (off : Nat) (lt : off = 4 ∨ off = 8 ∨ off = 16) :
      word v (framePtr j) off = word s (framePtr j) off := by
    unfold word
    rw [keep _ (by
      intro eq
      have bad := add_left_cancel eq
      rcases lt with rfl|rfl|rfl <;> exact absurd bad (by decide))]
  have size := b.small
  have regs : RegsPreserved (.x1 :: TopSeek.scratch) s v := by
    intro z hz
    exact (row.regs z hz).trans (a.regs z (fun bad => hz (List.mem_cons_of_mem _ bad)))
  have av : Parent v j (n+1) :=
    ⟨b.low,b.high,(regs _ (by decide)).trans b.root,(regs _ (by decide)).trans b.pass,
      (early 16 (by decide)).trans b.left,by
        rw [step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]⟩
  have openV : openAt v j := by
    right
    rw [early 4 (by decide),early 8 (by decide)]
    exact room.resolve_left (by omega)
  obtain ⟨u,path,next,node,same⟩ :=
    av.descendLog h deep pc (row.frame.trans a.ptr) openV cur
  rw [show 4*(count n-k)+36 = 4*(count n-k)+18+18 by omega]
  refine ⟨u,run.trans path,next,node,?_,?_,fun z hz => (congrFun same.mem z).trans (keep z hz),?_⟩
  · rw [word,MachineState.getMem,same.mem]; exact step
  · rw [word,MachineState.getMem,same.mem]; exact cur
  · intro z hz
    exact (same.regs z (fun bad => hz (List.mem_cons_of_mem _ bad))).trans (regs z hz)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

theorem keepRecord {z : Word} (hi : j < 64)
    (mem : ∀ v, v ≠ framePtr j+24 → u.getMem v = s.getMem v)
    (held : Held P s i z) (recZ : Record s z x) : Record u z x := by
  have lo := held.1.basic.1.1
  have upper := held.1.basic.1.2.1
  have eq := frame_nat (j := j) (by omega)
  have small : (framePtr j+24).toNat < 0x104000 := by
    have off : (24 : Word).toNat = 24 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have off : (8 : Word).toNat = 8 := rfl
  have high := BitVec.toNat_add_of_lt (show z.toNat + (8 : Word).toNat < 2^64 by omega)
  unfold Record
  rw [mem z (by intro e; rw [← e] at small; omega),
    mem (z+8) (by intro e; rw [← e] at small; omega)]
  exact recZ

theorem AtRow.filteredHit (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (head : ys.filter (sameTag m x) = y :: rest)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos)
    (draw : Held P s i (drawn s j n)) (active : Record s (drawn s j n) x)
    (peer : ∀ p (hp : p < ys.length), Held P s i (partner s j n (k+p)) ∧
      Record s (partner s j n (k+p)) ys[p]) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held P u i (u.getReg .x17) ∧ Held P u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        joinValue h hdr pos (if n%2 = 0 then (x,y) else (y,x)) := by
  obtain ⟨r,hr,e,lt,skip,matchEq,tail⟩ := tags.hit head
  obtain ⟨other,data⟩ := peer r hr
  rw [e] at data
  obtain ⟨u,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,lo,hi,mem,regs⟩ :=
    a.logHit b h deep lt skip matchEq pool ready fr cache draw other
  have one := keepRecord b.high mem draw active
  have two := keepRecord b.high mem other data
  have hd : TopHash.header u = hdr := by
    rw [TopHash.header,node,mem _ (by intro eq; exact absurd (add_left_cancel eq) (by decide))]
    exact header
  have posEq : u.getMem 0x2008 = pos := by
    rw [mem _ (by
      intro eq
      have bound := b.high
      have addr := frame_nat (j := j) (by omega)
      have off : (24 : Word).toNat = 24 := rfl
      have val := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega)] at val
      change 0x2008 = _ at val
      omega)]
    exact position
  refine ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,?_⟩
  split_ifs at lo hi ⊢
  · exact pairValue h hd posEq (by rw [lo]; exact one) (by rw [hi]; exact two)
  · exact pairValue h hd posEq (by rw [lo]; exact two) (by rw [hi]; exact one)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
variable {us vs result : List RowLabel} {cap p : Nat}

theorem AtRow.batchHit (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (batch : Batch m us vs p n x ys)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take cap).map (joinValue h hdr pos))
    (live : p < result.length)
    (head : ys.filter (sameTag m x) = y :: rest)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos)
    (draw : Held P s i (drawn s j n)) (active : Record s (drawn s j n) x)
    (peer : ∀ p (hp : p < ys.length), Held P s i (partner s j n (k+p)) ∧
      Record s (partner s j n (k+p)) ys[p]) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held P u i (u.getReg .x17) ∧ Held P u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        result[p] ∧ emitHalfStep (sameTag m) us vs (p+1) = n+1 ∧
      (p+1 < result.length → Batch m us vs (p+1) n x (ys.drop (r+1))) := by
  obtain ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,value⟩ :=
    a.filteredHit b h deep tags head pool ready fr cache header position draw active peer
  obtain ⟨atStep,next,_⟩ := batch.hit head eq live
  exact ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,value.trans next.symm,
    atStep,fun more => batch.next head eq more tail⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
