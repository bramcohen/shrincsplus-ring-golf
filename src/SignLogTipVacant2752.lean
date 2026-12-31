import SignLogTipLanded2752
import SignLogIndexedFields2752

/-! See docs/reduction/SignLogTipReply2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v z : MachineState} {l : Layer} {a : BitVec 256} {h : Hash} {im : Image}

def headSlot (l : Layer) := LogHeap.lists l (LowerFrames.cut l)

theorem head_span (l : Layer) :
    0xc0000 ≤ (headSlot l).toNat ∧ (headSlot l).toNat ≤ 0xfcf000 ∧
      (headSlot l).toNat % 8 = 0 :=
  LogHeap.list_span (by cases l <;> decide)

structure FirstSlot (l : Layer) (t : MachineState) : Prop where
  slot : TopHash.slot t = headSlot l
  start : TopHash.start t = headSlot l
  parent : TopHash.parent t = addr (LowerFrames.cut l / 2)
  modulus : TopHash.modulus t = 1

private theorem narrow (l : Layer) :
    ((LogHeap.lists l (LowerFrames.cut l)).truncate 32).zeroExtend 64 = headSlot l := by
  apply BitVec.eq_of_toNat_eq
  have bound := (head_span l).2.1
  unfold headSlot at *
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

theorem first_slot (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    FirstSlot l t := by
  obtain ⟨v,_,heap⟩ := init.heap
  have n := heap.readback (LowerFrames.cut l) (by cases l <;> decide) (by cases l <;> decide)
  have p := heap.readback (LowerFrames.cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
  have rd := TopSeek.word_eq_getWord32 (p := addr (LowerFrames.cut l)) (by cases l <;> decide) s
  have rp := TopSeek.word_eq_getWord32 (p := addr (LowerFrames.cut l / 2)) (by cases l <;> decide) s
  have par : TopHash.parent t = addr (LowerFrames.cut l / 2) := by
    rw [TopHash.parent,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) n.parent).trans ?_)
    cases l <;> rfl
  refine ⟨?_,?_,par,?_⟩
  · rw [TopHash.slot,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    have result := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) n.finish).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.start,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    have result := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) n.start).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.modulus,par,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    refine (rp 12).trans ((congrArg (BitVec.zeroExtend 64) p.modulus).trans ?_)
    cases l <;> rfl

theorem FirstSlot.space (data : FirstSlot l t) (ptr : t.getReg .x4 = addr (LowerFrames.cut l)) :
    TopHash.Space t := by
  obtain ⟨lo,hi,al⟩ := head_span l
  have endMem : 0xfcf000 + 32 ≤ MEMORY_BYTES := by decide
  constructor
  · rw [ptr]; constructor <;> cases l <;> decide
  · rw [data.parent]; constructor <;> cases l <;> decide
  · rw [data.slot]; exact ⟨by omega,by omega,al⟩
  · rw [ptr,data.slot]; exact le_trans (by cases l <;> decide) lo
  · rw [data.parent,data.slot]; exact le_trans (by cases l <;> decide) lo


theorem first_vacant (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    Tip.Vacant l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t := by
  have data := first_slot out init
  exact ⟨out.parsed,out.nonce,out.node,out.batch,data.slot,data.start,data.modulus,data.space out.node⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
