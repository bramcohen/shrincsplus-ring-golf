import Uniform2752JoinTwinTip
import Uniform2752JoinTipStep

/-! Full lazy tip execution for any hash table, without hypotheses on
the tree bytes, previous values, or agreement with a logical replay. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value scan)
open LowerFrames (tipPC seekPC)
open TopHash (slot start nonce tipState)
open HT3.Matched (Table old)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {s u t : MachineState} {A : List Body} {read : Body → Value} {m : Nat}


variable {l : Layer} {n : Nat}

theorem draw_any (q : Hash) (pc : s.pc = tipPC l) (ready : TopHash.TipReady s)
    (count : (start s).toNat + 32*n = (TopHash.slot s).toNat) :
    ∃ t a, Run q s t (blocks l) ∧ Parsed l t a ∧ TopHash.Frame s t ∧
      (t.getReg .x17).toNat = n := by
  have pick := from_count count
  let u := tipState s (tipPC l)
  let a := q (hashInput u)
  let z := writeHash u a
  have op := ready.lower_call pc
  have hash : Run q u z 1 := by
    exact .hash op.op op.ports.mode op.valid (by unfold u;rw [op.input];rfl)
  obtain ⟨answer,frame⟩ := op.answer a
  have data : Answer z a := ⟨answer.mode,answer.src,answer.bytes,answer.dst,answer.radix,answer.words⟩
  have here : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨t,last,out,keep⟩ := finish q here data
  refine ⟨t,_,?_,out,frame.trans ⟨?_,keep.mem,keep.index⟩,?_⟩
  · have cost : 0 + (1 + (blocks l - 1)) = blocks l := by cases l <;> rfl
    exact cost ▸ Run.trans (.steps op.prep) (hash.trans last)
  · intro r hr
    apply keep.keep
    intro bad
    apply hr
    simp only [clobber,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have eq : z.getReg .x17 = nonce s := (TopHash.lower_regs l s).2
    rw [keep.keep .x17 (by decide),eq,pick]

theorem step_any (q : Hash) (pc : s.pc = tipPC l) (ready : TopHash.TipReady s)
    (h : Table s n 1) :
    ∃ u t, Run q s t (blocks l) ∧ TopHash.Frame s u ∧
      start u = start s ∧ TopHash.slot u = TopHash.slot s ∧
      (u.getReg .x17).toNat = n ∧ AnyAdded u t l n ∧
      extractWord32 (t.getMem (TopHash.slot s+16)) 0 = BitVec.ofNat 32 n := by
  obtain ⟨u,a,path,data,f,pick⟩ := draw_any q pc ready h.count
  obtain ⟨space,pos,modEq⟩ := h.space.move f
  have frame := f.regs .x4 (by decide)
  have beginEq : start u = start s := by
    rw [start,start,frame,f.mem _ (.inr h.space.nodeFrame.lo)]
  have table : Table u n 1 := by
    refine ⟨space,?_,?_,?_,h.fit,modEq.trans h.modEq⟩
    · rw [frame,beginEq]; exact h.before
    · rw [beginEq]; exact h.aligned
    · rw [beginEq,pos]; exact h.count
  obtain ⟨t,k,go,_,added⟩ := insert_any data table
  refine ⟨u,t,path.trans (.steps go),f,beginEq,pos,pick,added,?_⟩
  rw [← pos,added.link,← pick]
  rfl

#print axioms step_any
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
