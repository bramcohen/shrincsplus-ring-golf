import SignLogCapLowerCredit2752
import SignLogCapLowerChanged2752
import SignLogCapLowerRecord2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr seekPC)
open TopSeek (loc incWord stateAddr)
open TopSeek.Deep (Changed matchAt)
open OwnerMatched.Meter (pending)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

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

#print axioms Current.row
end Alias29.U2752.LogHeap.Meter
