import SignLogOfferBuilder2752
import SignLogIndexedOffers2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Preserved)
open Uniform2752.Digest (Place)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {p : Place} {s old decoded u v : MachineState} {h : Hash}
    {n k j : Nat} {qs : List Query}

theorem counted_steps (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s)
    (lead : LowerFrames.Leaf l (resultPC l) s u) (built : Leaf.Built l h u v) :
    ∃ t, Report LogCap.extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      Span h l v t (blocks l) (ordinary l) (blocks l + ordinary l) := by
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨I,search,start⟩ := run u v lead built
  obtain ⟨w,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,hb,ho⟩ := start w ready
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have slotsEq := initial_slots ready
  obtain ⟨t,last,done⟩ := loop_steps search init here (by omega) (by omega)
  have out := done.pre (keep.trans (installed ready))
  refine ⟨t,out.report extra_safe,out.frame,out.frame.counts tab,
    (first.thenSpan last).weaken ?_ ?_ ?_⟩
  · omega
  · unfold reserve
    rw [small]
    omega
  · unfold reserve
    rw [small]
    omega

theorem request_steps (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s) :
    ∃ t, Report LogCap.extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      Span h l s t (LogCap.rowCost l).1 ((LogCap.rowCost l).2 - 3082492)
        (4 + leafSteps l + (blocks l + ordinary l)) := by
  obtain ⟨u,v,lead,built,first⟩ := builder_span req h
  obtain ⟨t,out,keep,table,last⟩ := counted_steps req tab run lead built
  obtain ⟨a,b⟩ := LogCap.accounting l
  refine ⟨t,out,keep,table,?_⟩
  rw [← a,← b,Nat.add_sub_cancel]
  cases l <;> exact first.thenSpan last

#print axioms counted_steps
#print axioms request_steps
end Alias29.U2752.SignerLog.Scan.Offers
