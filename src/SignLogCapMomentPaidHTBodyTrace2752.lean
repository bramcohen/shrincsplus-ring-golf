import SignLogCapBuilder2752
import SignLogCapMomentPaidOfferTrace2752
import SignLogHeapFramedRuns2752

/-! Exact raw request lists for the installed lower HT row bodies.
See docs/reduction/SharedPaidHTBodyTrace2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan (allCounts)
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Request Report)
open SignerLog (image)
open SignerLog.Scan.Offers (ResultAt after_builder extra_safe raw_calls_of_stopped_prefix)
open LowerLeaf.All (blocks)
open LogHeap.Logical.Traverse (result_ht0 result_ht1)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
  (PrefixCalls steps_calls hash_calls)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

private theorem leaf_raw_prefix {h : Hash} {s t : MachineState} {qs : List Query} {k o : ℕ}
    (trace : SignerLog.Leaf.Trace h s t qs k o) : PrefixCalls h image s t qs := by
  induction trace with
  | steps run => exact steps_calls h run
  | hash op _ => simpa only [op.input] using hash_calls h op.op op.mode op.valid
  | trans _ _ first tail => exact first.trans tail

variable {l : Layer} {s : MachineState} {p : Place}

/-- Retain the exact request trace of the physical launch and builder. -/
theorem built_with_calls {A : Word → Prop} {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ (u v : MachineState) (qs : List Query),
      LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) ∧ PrefixCalls h image s v qs := by
  obtain ⟨u,run,leaf⟩ := enter req.pc
  rw [req.link] at leaf
  have pc : u.pc = LowerLeaf.base l := by rw [leaf.pc]; cases l <;> rfl
  have sp := (leaf.kept .x2 (by decide)).trans req.base
  obtain ⟨v,qs,k',o,trace,len,cost,out⟩ := SignerLog.Leaf.build h pc sp
  refine ⟨u,v,qs,leaf,out,.steps run (trace.fixed.weaken len.le ?_),
    (steps_calls h run).trans (leaf_raw_prefix trace)⟩
  unfold residual
  omega

/-- The installed HT0 or HT1 body with an exact raw call list through the reported endpoint. -/
theorem ht_report_with_calls {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : allCounts (Signer.Scan.Bitmap.mem s))
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) ∧
      PrefixCalls h image s t qs := by
  obtain ⟨u,v,qs,lead,built,front,frontCalls⟩ := built_with_calls req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  have body : ResultAt h p l v := by
    rcases lower with eq | eq
    · subst l
      exact result_ht0 pc env zero
    · subst l
      exact result_ht1 pc env zero
  obtain ⟨t,span,report⟩ := body
  obtain ⟨d,rs,path,trace,_⟩ := span.path
  have searchCalls : PrefixCalls h image v t rs := ⟨d,raw_calls_of_stopped_prefix path trace⟩
  have frame := keep.frame extra_safe
  have rep : Report extra p l s t := by
    refine ⟨report.back, report.tag, report.base,
      fun q hq => (report.frame q hq).trans (frame q hq), ?_⟩
    intro tag
    obtain ⟨key,pairs⟩ := report.selected tag
    exact ⟨key.trans (keep _ (by decide)), pairs⟩
  have bounds : SignerLog.Scan.Offers.blocks l = (search l).1 ∧
      SignerLog.Scan.Offers.ordinary l = (search l).2 := by
    cases l <;> exact ⟨rfl,rfl⟩
  have tail : FixedSegment image h (Eq t) v (search l).1 (search l).2 := by
    rw [← bounds.1, ← bounds.2]
    simpa only [Nat.add_zero] using span.fixed.bind (b' := 0) (o' := 0)
      (fun w (hw : w = t) => FixedSegment.next (post := Eq t) hw.symm)
  obtain ⟨b,o⟩ := accounting l
  refine ⟨t,qs ++ rs,rep,?_,frontCalls.trans searchCalls⟩
  rw [← b, ← o, Nat.add_sub_cancel]
  exact front.bind fun w eq => by cases eq; exact tail

#print axioms built_with_calls
#print axioms ht_report_with_calls

end Alias29.U2752.LogCap
