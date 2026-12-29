import SignLogOfferSpan2752
import SignLogLeafPrefix2752
import SignLogWalk2752

/-! See docs/reduction/SignLogOfferBuilder2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer treePC resultPC)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Preserved)
open Uniform2752.Digest (Place)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {p : Place} {s old decoded u : MachineState} {h : Hash} {n k : Nat}

private def launchWords (l : Layer) : PathWindow.Walk.Blocks :=
  [(treePC l,[0x000b21b7,0x0011b023,0x00b1b423,
    LowerFrames.choose l 0x6b4000ef 0x724000ef 0x6fc000ef])]

private theorem entry_prefix (pc : s.pc = treePC l) (run : Steps image s 4 4 u) (h : Hash) :
    Prefix image h (stop l) s u 4 ∧ TracePrefix h (stop l) s u 4 [] := by
  have site : PathWindow.Walk.Placed image (launchWords l) := by
    unfold launchWords
    rw [PathWindow.Walk.Placed]
    refine ⟨?_,True.intro⟩
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have valid : PathWindow.Walk.test (launchWords l) 4 s.pc := by
    rw [pc]
    cases l <;> decide +kernel
  exact PathWindow.Quiet.sound h (PathWindow.Walk.transfer l site site valid run le_rfl).2

theorem builder_span (req : Request LogCap.extra old decoded p n k l s) (h : Hash) :
    ∃ u v, LowerFrames.Leaf l (resultPC l) s u ∧ Leaf.Built l h u v ∧
      Span h l s v (LowerLeaf.All.blocks l) (4 + LogCap.residual l) (4 + leafSteps l) := by
  obtain ⟨u,run,lead⟩ := LogCap.enter req.pc
  rw [req.link] at lead
  obtain ⟨front,empty⟩ := entry_prefix req.pc run h
  have pc : u.pc = LowerLeaf.base l := by rw [lead.pc]; cases l <;> rfl
  have sp := (lead.kept .x2 (by decide)).trans req.base
  obtain ⟨v,qs,j,o,path,calls,trace,len,cap,_,cost,built⟩ := Leaf.build_prefix h pc sp
  refine ⟨u,v,lead,built,?_,4+j,qs,front.trans path,empty.trans calls,by omega⟩
  have seg := trace.fixed.bind (final := fun w => w = v) (b' := 0) (o' := 0)
    (fun w e => FixedSegment.next (Eq.symm (show v = w from e)))
  refine .steps run (seg.weaken len.le ?_)
  unfold LogCap.residual
  omega

theorem request_span (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s) :
    ∃ t, Report LogCap.extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      Span h l s t (LogCap.rowCost l).1 ((LogCap.rowCost l).2 - 3082492)
        (4 + leafSteps l + fuel l) := by
  obtain ⟨u,v,lead,built,first⟩ := builder_span req h
  obtain ⟨t,out,keep,table,last⟩ := counted_span req tab run lead built
  obtain ⟨a,b⟩ := LogCap.accounting l
  refine ⟨t,out,keep,table,?_⟩
  rw [← a,← b,Nat.add_sub_cancel]
  cases l <;> exact first.thenSpan last

end Alias29.U2752.SignerLog.Scan.Offers
