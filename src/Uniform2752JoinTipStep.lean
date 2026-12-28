import Uniform2752JoinFirst
import Uniform2752JoinTipInsert
import TopHashEntry

/-! One successful lower tip append, including the first HASH, optional
second HASH, reduction, write, clean scan and return to the caller. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value scan)
open LowerFrames (tipPC seekPC)
open TopHash (slot start)
open HT3.Matched (Table old)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {s u t : MachineState} {A : List Body} {read : Body → Value} {m : Nat}

theorem advance (h : Table s A.length m) (prior : JoinExtend.Records s read A) (f : TopHash.Frame s u) :
    Table u A.length m ∧ JoinExtend.Records u read A ∧ start u = start s ∧ TopHash.slot u = TopHash.slot s := by
  obtain ⟨space,pos,modEq⟩ := h.space.move f
  have frame := f.regs .x4 (by decide)
  have beginEq : start u = start s := by
    rw [start,start,frame,f.mem _ (.inr h.space.nodeFrame.lo)]
  refine ⟨⟨space,?_,?_,?_,h.fit,modEq.trans h.modEq⟩,?_,beginEq,pos⟩
  · rw [frame,beginEq]; exact h.before
  · rw [beginEq]; exact h.aligned
  · rw [beginEq,pos]; exact h.count
  · have keep : JoinExtend.Kept s u := fun z hz _ _ => f.mem z hz
    intro i hi
    have addr : old u i = old s i := by rw [old,beginEq]; rfl
    have lo := JoinExtend.old_cell h keep hi 0#64 (by decide)
    rw [BitVec.add_zero] at lo
    rw [addr,JoinWrite.At,lo,JoinExtend.old_cell h keep hi 8 (by decide),
      JoinExtend.old_cell h keep hi 24 (by decide)]
    exact prior i hi

structure Returned (l : Layer) (s t : MachineState) (n : Nat) : Prop where
  pc : t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7)
  regs : RegsPreserved TopHash.clobber s t
  startEq : start t = start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  link : extractWord32 (t.getMem (TopHash.slot s+16)) 0 = BitVec.ofNat 32 n
  label : extractWord32 (t.getMem (TopHash.slot s+24)) 0 = 0
  keep : JoinExtend.Kept s t
  tree : t.getMem 0x2008 = s.getMem 0x2008
  count : (start t).toNat + 32*(n+1) = (TopHash.slot t).toNat

theorem returned {l : Layer} {n : Nat} (f : TopHash.Frame s u)
    (pick : (u.getReg .x17).toNat = n) (base : start u = start s) (pos : TopHash.slot u = TopHash.slot s)
    (a : Added u t l n) : Returned l s t n := by
  refine ⟨a.pc.trans (by rw [f.regs .x7 (by decide)]),?_,a.startEq.trans base,
    a.endEq.trans (by rw [pos]),?_,?_,?_,a.tree.trans f.tree,a.count⟩
  · intro r hr
    refine (a.regs r ?_).trans (f.regs r hr)
    intro bad
    apply hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl <;> decide
  · rw [← pos,a.link,← pick]
    rfl
  · rw [← pos,a.label]
  · intro z hz ne away
    exact (a.keep z hz (by rw [f.regs .x4 (by decide)];exact ne)
      (by rw [pos];exact away)).trans (f.mem z hz)

theorem step {l : Layer} {T : Tree} {j : Nat} (q : Hash) (f : Tree.Prepare)
    (hl : T.layer = layer l) (lo : leaves T.layer ≤ j) (hi : j < 2*leaves T.layer)
    (pc : s.pc = tipPC l) (ready : TopHash.TipReady s)
    (h : Table s A.length 1) (small : A.length < 8)
    (input : Input s (T.producer j) (firstBody f q j A.length))
    (prior : JoinExtend.Records s ((scan T f).read (table q) j) A)
    (unique : ((A ++ [T.tip f (table q) j A.length]).map ((scan T f).read (table q) j)).Nodup) :
    ∃ t, Run q s t (blocks l) ∧ Returned l s t A.length ∧
      JoinExtend.Records t ((scan T f).read (table q) j) (A ++ [T.tip f (table q) j A.length]) := by
  obtain ⟨u,a,path,data,frame,pick,answer⟩ := issue q f hl lo hi pc ready h.count small input
  obtain ⟨space,records,base,pos⟩ := advance h prior frame
  obtain ⟨t,k,go,_,added,next⟩ := insert data space records answer unique
  exact ⟨t,path.trans (.steps go),returned frame pick base pos added,next⟩

#print axioms advance
#print axioms step
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
