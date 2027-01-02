import SignLogCapLowerDebit2752
import SignLogCapLowerTable2752
import SignLogCapLowerCredit2752
import SignLogCapLowerRecord2752
import SignLogCapLowerSaveSite2752
import SignLogCapLowerOrdered2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open TopSeek.Deep (Changed)
variable {l : Layer} {s t : MachineState} {j k step r : Nat} {p w : Word}

theorem Room.source (a : Room l j p) (hi : j < count l) : TopHash.Span p 16 := by
  have b := a.bounds hi
  have limit : 0xfcf000 ≤ MEMORY_BYTES := by decide
  exact ⟨by omega,by omega,a.align⟩

theorem Bounds.sources (a : Bounds l j k step r s) (ports : TopHash.Ports s)
    (space : TopHash.Span (s.getReg .x4) 64) (out : Changed s t w)
    (peer : live l j (width step) p)
    (x : t.getReg .x17 = if s.getReg .x14 != 0 then p else record l k (step/2))
    (y : t.getReg .x18 = if s.getReg .x14 != 0 then record l k (step/2) else p) :
    TopHash.PairReady t := by
  have lt := a.ht
  have size : width step ≤ capacity l j := by unfold width; omega
  have next : step/2+1 ≤ capacity l k := by rw [a.same]; omega
  have left := (room_live a.peer size peer).source a.peer
  have right := (room_live a.draw next (latest l k (step/2))).source a.draw
  refine ⟨⟨(out.regs _ (by decide)).trans ports.mode,
    (out.regs _ (by decide)).trans ports.src,(out.regs _ (by decide)).trans ports.bytes,
    (out.regs _ (by decide)).trans ports.dst,(out.regs _ (by decide)).trans ports.radix⟩,
    ?_,?_,?_,?_⟩
  · rw [out.frame,out.regs .x6 (by decide)]; exact a.deep
  · rw [out.frame]; exact space
  · rw [x]; split <;> assumption
  · rw [y]; split <;> assumption
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count count_le addr addr_nat base)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr)
variable {l : Layer} {s t : MachineState} {i n m : Nat} {w : Word}

theorem frame_gap (hi : i < count l) : addr (i/2) + 8 ≠ addr i + 24 := by
  have small := hi.trans_le (count_le l)
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_add,addr_nat (by omega),addr_nat small.le,base,base] at h
  change (0x92000 + 64 * (i / 2) + 8) % 2^64 =
    (0x92000 + 64 * i + 24) % 2^64 at h
  omega

theorem table_changed (hi : i < count l) (ptr : s.getReg .x4 = addr i)
    (parent : TopHash.parent s = addr (i/2)) (out : Changed s t w)
    (tab : HT3.Matched.Table s n m) :
    HT3.Matched.Table t n m ∧ TopHash.parent t = addr (i/2) := by
  have keep : t.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    apply out.keep
    unfold stateAddr
    intro eq
    have bad := (BitVec.add_right_inj (s.getReg .x4)).mp
      ((BitVec.add_zero _).trans eq)
    exact absurd bad (by decide)
  have par : TopHash.parent t = TopHash.parent s := by
    rw [TopHash.parent,TopHash.parent,out.frame,out.keep]
    rw [stateAddr,Ne,BitVec.add_right_inj]
    decide
  have md : TopHash.modulus t = TopHash.modulus s := by
    rw [TopHash.modulus,TopHash.modulus,par,out.keep]
    rw [stateAddr,ptr,parent]
    exact frame_gap hi
  have start : TopHash.start t = TopHash.start s := by
    rw [TopHash.start,TopHash.start,out.frame,keep]
  have pos : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot,TopHash.slot,out.frame,keep]
  have space : TopHash.Space t := by
    constructor <;> simp only [out.frame,par,pos]
    exacts [tab.space.nodeFrame,tab.space.parentFrame,tab.space.dest,
      tab.space.nodeBefore,tab.space.parentBefore]
  refine ⟨⟨space,?_,?_,?_,tab.fit,md.trans tab.modEq⟩,par.trans parent⟩
  · rw [out.frame,start]; exact tab.before
  · rw [start]; exact tab.aligned
  · rw [start,pos]; exact tab.count
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (addr seekPC)
open TopSeek (loc incWord stateAddr)
open TopSeek.Deep (Changed)
open OwnerMatched.Meter (pending)
variable {l : Layer} {s : MachineState} {a : Account} {i j k m step r : Nat}

structure Current (l : Layer) (i : Nat) (a : Account) (m : Nat) (s : MachineState) : Prop where
  deep : i ∈ below l
  valid : Account.Valid l a
  free : a.len i < capacity l i
  ptr : s.getReg .x4 = addr i
  par : TopHash.parent s = addr (i/2)
  ports : TopHash.Ports s
  tab : HT3.Matched.Table s (a.len i) m

def RowResult (l : Layer) (i j k step r v m : Nat) (a : Account) (s : MachineState)
    (h : Hash) : Prop :=
  (∃ t, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧
    (a.scan i v).swept i = start (step+1) ∧ t.pc = seekPC l ∧ Changed s t (incWord s)) ∨
  (0 < v ∧ Produced l a ((a.scan i v).bump i) i v ∧
    ∃ t u, FixedSegment SignerLog.image h (fun w => w = pending l u) s 1 (77+4*v) ∧
      Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
        ((record l j (r+v)).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then record l j (r+v-1)
                        else record l k (step/2)) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then record l k (step/2)
                        else record l j (r+v-1)) ∧
      TopHash.PairReady t ∧ HT3.Matched.Table t (a.len i) m ∧
      TopHash.parent t = addr (i/2) ∧
      TopHash.Parsed t u (h (TopHash.packet (TopHash.pairWords t))) (t.getReg .x17) (t.getReg .x18))

theorem Current.row (h : Hash) (c : Current l i a m s) (pc : s.pc = loc (seekPC l) 24)
    (b : Bounds l j k step r s) (child : j = 2*i ∨ j = 2*i+1)
    (cur : a.swept i = start step + r) :
    ∃ v, r+v ≤ width step ∧ Charge l a i step r v ∧ RowResult l i j k step r v m a s h := by
  obtain ⟨t,v,path,limit,paid,out⟩ := b.charge pc c.valid c.deep child cur
  refine ⟨v,limit,paid,?_⟩
  rcases out with miss | ⟨pos,here,change,peer,x,y⟩
  · exact .inl ⟨t,path,miss⟩
  have ready := b.sources c.ports c.tab.space.nodeFrame change peer x y
  have high := (Finset.mem_Ico.mp c.deep).2
  obtain ⟨tab,par⟩ := table_changed (l := l) (by omega) c.ptr c.par change c.tab
  obtain ⟨u,last,data,_⟩ := OwnerMatched.Meter.pair_record (l := l) h here ready tab.space
  refine .inr ⟨pos,paid.produce c.deep c.free,t,u,?_,change,x,y,ready,tab,par,data⟩
  exact (FixedSegment.steps path last).weaken le_rfl (by omega)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent)
open OwnerMatched.Meter (pending)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Uniform2752.Digest (Place)

open LowerFrames (count)
variable {b c : Nat} {h : Hash}

theorem SaveSite.save (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y)
    (pair : j < count l / 2 → Both l a j (x,y)) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧
      cost ≤ returnCost j (a.len j) ∧ SaveResult p l a j s u := by
  rw [returnCost]
  split
  next front =>
    have lo := site.lo
    have inner : j < count l / 2 := by
      cases l <;> simp only [count,LowerFrames.choose] <;> omega
    have parent : TopHash.parent s = s.getReg .x6 := by
      rw [site.par,site.root,show j/2 = 1 by omega]
    exact site.arena.index_return p data (by omega) site.free site.tab (site.front front).1
      site.slot (pair inner) site.ptr site.mode site.ctrl parent (site.front front).2
  next deep => exact site.deep p data (by omega) pair

theorem SaveSite.commit {initialState : MachineState} (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y)
    (pair : j < count l / 2 → Both l a j (x,y))
    (run : FixedSegment SignerLog.image h (fun u => u = pending l t) initialState b c) :
    ∃ u, FixedSegment SignerLog.image h (fun v => v = u) initialState b (c + returnCost j (a.len j)) ∧
      SaveResult p l a j s u := by
  obtain ⟨u,k,path,cost,out⟩ := site.save p data pair
  refine ⟨u,run.bind (b' := 0) (o' := returnCost j (a.len j)) ?_,out⟩
  intro v eq
  subst v
  exact (FixedSegment.steps path (FixedSegment.next
    (post := fun w => w = u) (s := u) (h := h) rfl)).weaken le_rfl cost
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (pointer)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open LowerFrames (addr_nat count_le)
open TopSeek (stateAddr)
open TopSeek.Deep (Changed)
variable {i v : Nat} {w : Word}

theorem SaveSite.changed (site : SaveSite l a i m s)
    (valid : Account.Valid l (a.scan i v)) (change : Changed s t w) :
    SaveSite l (a.scan i v) i m t := by
  have hi := site.hi.trans_le (count_le l)
  have low : (stateAddr s).toNat < 0xc0000 := by
    rw [stateAddr,site.ptr,BitVec.toNat_add,addr_nat hi.le,LowerFrames.base]
    change (0x92000 + 64*i + 24) % 2^64 < 0xc0000
    omega
  have keep : t.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    apply change.keep
    unfold stateAddr
    intro eq
    have bad := (BitVec.add_right_inj (s.getReg .x4)).mp ((BitVec.add_zero _).trans eq)
    exact absurd bad (by decide)
  obtain ⟨tab,par⟩ := table_changed site.hi site.ptr site.par change site.tab
  refine ⟨site.arena.changed change low valid rfl,site.lo,site.hi,site.free,tab,?_,?_,
    change.frame.trans site.ptr,(change.regs .x7 (by decide)).trans site.mode,
    (change.regs .x3 (by decide)).trans site.ctrl,(change.regs .x6 (by decide)).trans site.root,
    par,?_⟩
  · rw [TopHash.start,change.frame,keep]; exact site.base
  · rw [TopHash.slot,change.frame,keep]; exact site.slot
  · intro front
    refine ⟨(site.front front).1,?_⟩
    rw [← (site.front front).2,change.frame,pointer,pointer,
      WordMem.getWord32_eq,WordMem.getWord32_eq,change.keep]
    have := site.lo
    rw [stateAddr,site.ptr]
    rcases show i = 2 ∨ i = 3 by omega with rfl|rfl <;> decide
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Scan (cur)
open LowerFrames (seekPC)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Uniform2752.Digest (Place)

open TopSeek (stateAddr)
open TopSeek.Deep (Changed)
open TopSeek (loc incWord)
variable {i k step r : Nat}

theorem SaveSite.finish_row (p : Place) (h : Hash) (site : SaveSite l a i m s)
    (deep : i ∈ below l) (ports : TopHash.Ports s)
    (pc : s.pc = loc (seekPC l) 24) (b : Bounds l j k step r s)
    (d : Drawn l a i j k step) (len : a.len j = width step)
    (cur : a.swept i = start step + r) :
    ∃ v, r+v ≤ width step ∧ Charge l a i step r v ∧
      ((∃ t, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧
        (a.scan i v).swept i = start (step+1) ∧ t.pc = seekPC l ∧ Changed s t (incWord s) ∧
        SaveSite l (a.scan i v) i m t) ∨
       (0 < v ∧ Produced l a ((a.scan i v).bump i) i v ∧
         ∃ t u, FixedSegment SignerLog.image h (fun z => z = u) s 1
           ((77+4*v)+returnCost i (a.len i)) ∧
           Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
             ((record l j (r+v)).truncate 32)) ∧ SaveResult p l (a.scan i v) i t u)) := by
  have current : Current l i a m s :=
    ⟨deep,site.arena.valid,site.free,site.ptr,site.par,ports,site.tab⟩
  have child : j = 2*i ∨ j = 2*i+1 := by have := d.peer; omega
  obtain ⟨v,le,paid,miss|hit⟩ := current.row h pc b child cur
  · obtain ⟨t,run,idx,pos,change⟩ := miss
    exact ⟨v,le,paid,.inl ⟨t,run,idx,pos,change,site.changed paid.valid change⟩⟩
  obtain ⟨pos,price,t,u,run,change,left,right,_,_,_,data⟩ := hit
  have pair := d.pair (v := v) b (by rw [len]; exact le) pos left right
  have movedSite := site.changed paid.valid change
  obtain ⟨last,path,out⟩ := movedSite.commit p data (fun _ => pair) run
  exact ⟨v,le,paid,.inr ⟨pos,price,t,last,path,change,out⟩⟩
end

end Alias29.U2752.LogHeap.Meter
