import SignLogOfferReveal2752

/-! See docs/reduction/SignLogOfferSpan2752.md. -/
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

theorem counted_span (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s)
    (lead : LowerFrames.Leaf l (resultPC l) s u) (built : Leaf.Built l h u v) :
    ∃ t, Report LogCap.extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      Span h l v t (blocks l) (ordinary l) (fuel l) := by
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨I,search,start⟩ := run u v lead built
  obtain ⟨w,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,hb,ho⟩ := start w ready
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have slotsEq := initial_slots ready
  obtain ⟨t,last,done⟩ := loop search init here (by omega) (by omega)
  have out := done.pre (keep.trans (installed ready))
  refine ⟨t,out.report extra_safe,out.frame,out.frame.counts tab,
    (first.thenSpan last).weaken ?_ ?_ ?_⟩
  · omega
  · unfold reserve
    rw [small]
    omega
  · unfold fuel
    omega

theorem extend_span (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s)
    (lead : LowerFrames.Leaf l (resultPC l) s u) (built : Leaf.Built l h u v)
    (prefixRun : Prefix image h (stop l) s v j)
    (trace : TracePrefix h (stop l) s v j qs) :
    ∃ t d rs, Report LogCap.extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      FixedSegment image h (fun w => w = t) v (blocks l) (ordinary l) ∧
      Prefix image h (stop l) s t (j+d) ∧ TracePrefix h (stop l) s t (j+d) (qs ++ rs) ∧
      d ≤ fuel l := by
  obtain ⟨t,out,keep,table,span⟩ := counted_span req tab run lead built
  obtain ⟨d,rs,path,calls,small⟩ := span.path
  exact ⟨t,d,rs,out,keep,table,span.fixed,prefixRun.trans path,trace.trans calls,small⟩

end Alias29.U2752.SignerLog.Scan.Offers
