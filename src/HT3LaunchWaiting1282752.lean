import HT3LaunchRefillMatch2752

/-! Recover the caller's live list and its right child's zero label.
STEP changed when drawing down from 128. The list bounds did not. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x z t u v y : MachineState}
  {k : Nat}

structure Waiting128 (t : MachineState) : Prop where
  step : word t (addr 128) 24 = 2
  cursor : word t (addr 128) 28 = 0
  start : word t (addr 128) 0 = 0x3c3030
  finish : (word t (addr 128) 4).toNat = 0x3c3050
  right : word t (addr 257) 0 = 0x48f7f8
  zero : label t 0x48f7f8 = 0

theorem Waiting128.move (a : Waiting128 t)
    (keep : ∀ p ∈ [addr 128+24,addr 128,addr 257,0x48f810], u.getMem p = t.getMem p) :
    Waiting128 u := by
  obtain ⟨step,cursor,start,finish,right,zero⟩ := a
  constructor <;> first
    | rw [word,keep _ (by decide)]; assumption
    | rw [label,word,keep _ (by decide)]; exact zero

/-- The frame 257 label lies above the output list of frame 129.
Check each of the seven writes in that subtree. -/
theorem Prepared.right257 (a : Prepared m h s x z) :
    word z (addr 128) 0 = 0x3c3030 ∧ label z 0x48f7f8 = 0 := by
  obtain ⟨_,_,u,_,_,_,b,d⟩ := a.trace
  have fifth := d.before.seek
  obtain ⟨_,_,_,_,_,_,ins,_,asc,_,_,_,_,_,_,down,_⟩ := fifth.trace
  have saved := d.before.group.other_record (q := 0x48f810) (by decide) (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold outsideRecord <;> decide)
  constructor
  · rw [word,d.compared.keep _ (by decide),
      d.before.group.preserved.keep _ (by decide) (by decide) (by decide)]
    exact fifth.start
  · change (extractWord32 (z.getMem 0x48f810) 0).zeroExtend 64 = _
    rw [d.compared.keep _ (by decide),saved,MachineState.getMem,down.mem]
    have read := (asc.keep 0x48f810 (by decide)).trans
      (ins.join.keep _ (by decide) (by decide) (by decide) (by decide))
    have zero : extractWord32 (u.getMem 0x48f810) 0 = 0 := BitVec.eq_of_toNat_eq b.record.label
    rw [← read] at zero
    exact congrArg (BitVec.zeroExtend 64) zero

theorem Retry.waiting (a : Retry m s z t) (prior : Prepared m h s x z) : Waiting128 t := by
  obtain ⟨p,q,_,_,_,read,_,drain,_,kept⟩ := a.trace
  have same (i : Word) (ne : i ≠ addr 128+24) : t.getMem i = p.getMem i :=
    (congrFun kept.mem i).trans (drain.keep i ne)
  obtain ⟨start,zero⟩ := prior.right257
  refine ⟨a.step128,a.cursor128,?_,?_,?_,?_⟩
  · rw [word,a.keep _ (by decide)]; exact start
  · rw [word,same _ (by decide)]; exact read.finish
  · rw [word,same _ (by decide)]; exact read.right
  · rw [label,word,a.keep _ (by decide)]; exact zero

theorem Compared256.waiting (b : Compared256 m h s z y t k) (a : Prepared m h s x z) :
    Waiting128 t := by
  obtain ⟨_,_,_,back,_,_,_,_,out⟩ := b.source.trace
  obtain ⟨_,_,_,retry,_,_,advance,_,kept⟩ := back.trace
  apply (retry.waiting a).move
  intro p hp
  refine (b.result.keep p ?_).trans ((out.preserved.keep p ?_ ?_ ?_).trans
    ((congrFun kept.mem p).trans (advance.keep p ?_)))
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide

#print axioms Waiting128.move
#print axioms Prepared.right257
#print axioms Retry.waiting
#print axioms Compared256.waiting
end Alias29.U2752.HT3.Launch.Group
