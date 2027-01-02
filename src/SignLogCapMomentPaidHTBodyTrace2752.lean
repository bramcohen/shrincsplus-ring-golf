import SignLogCapBuilder2752
import SignLogCapCountRows2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogHeapFramedRuns2752
import SignLogLeafPrefix2752
import SignLogA5Groups2752

/-! Exact raw request lists for the installed lower HT row bodies.
See docs/reduction/SharedPaidHTBodyTrace2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan (allCounts)
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Request Report Following)
open Signer.Scan.Attached.Route.LowerCall (Preserved)
open SignerLog (image)
open SignerLog.Scan.Offers (FramedResultAt after_builder extra_safe)
open SignerLog.Scan.TargetStages (permitted)
open Price (TimedCalls)
open LowerLeaf.All (blocks)
open LogHeap.Logical.Traverse (result_with_frame fits_ht0 fits_ht1)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (PrefixCalls)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {l : Layer} {s : MachineState} {p : Place}

theorem permitted_off_message {a : Uniform2752.Reuse.Mask.Addr} {q : Query}
    (ok : permitted a q) (entry : MachineState) : q ∉ Set.range (message entry) := by
  rintro ⟨sa,eq⟩
  have tag := Uniform2752.GiveUp.LogRows.message_tag entry sa
  rw [eq] at tag
  exact ok.1 (BitVec.eq_of_toNat_eq tag)

/-- Retain the exact request trace and packet permissions of the launch and builder. -/
theorem built_with_permitted_calls {A : Word → Prop} {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ (u v : MachineState) (qs : List Query),
      LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) ∧
      TimedCalls h image s v qs ∧ ∀ a, ∀ q ∈ qs, permitted a q := by
  obtain ⟨u,run,leaf⟩ := enter req.pc
  rw [req.link] at leaf
  have pc : u.pc = LowerLeaf.base l := by rw [leaf.pc]; cases l <;> rfl
  have sp := (leaf.kept .x2 (by decide)).trans req.base
  obtain ⟨v,qs,_,_,path,calls,trace,len,_,_,cost,out⟩ := SignerLog.Leaf.build_prefix h pc sp
  have timed := Price.TimedCalls.of_stopped path calls
  refine ⟨u,v,qs,leaf,out,.steps run (trace.fixed.weaken len.le ?_),
    (Price.TimedCalls.of_steps run).trans timed,?_⟩
  · unfold residual
    omega
  · intro a
    exact (LowerLeaf.installedQueries a pc pc sp sp rfl rfl calls calls len len).2

theorem built_with_timed_calls {A : Word → Prop} {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ (u v : MachineState) (qs : List Query),
      LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) ∧ TimedCalls h image s v qs := by
  obtain ⟨u,v,qs,leaf,out,price,trace,_⟩ := built_with_permitted_calls req h
  exact ⟨u,v,qs,leaf,out,price,trace⟩

/-- The installed HT0 or HT1 body with an exact raw call list through the reported endpoint. -/
theorem ht_report_with_builder_permissions {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : allCounts (Signer.Scan.Bitmap.mem s))
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (builderCalls searchCalls : List Query),
      Report extra p l s t ∧ Preserved s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) ∧
      TimedCalls h image s t (builderCalls ++ searchCalls) ∧
      ∀ a, ∀ q ∈ builderCalls, permitted a q := by
  obtain ⟨u,v,qs,lead,built,front,frontCalls,allowed⟩ := built_with_permitted_calls req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  have body : FramedResultAt h p l v := by
    rcases lower with eq | eq
    · subst l
      exact result_with_frame fits_ht0 pc env zero
    · subst l
      exact result_with_frame fits_ht1 pc env zero
  obtain ⟨t,span,done⟩ := body
  obtain ⟨_,rs,path,trace,_⟩ := span.path
  have searchCalls := Price.TimedCalls.of_stopped path trace
  have full := done.pre keep
  have bounds : SignerLog.Scan.Offers.blocks l = (search l).1 ∧
      SignerLog.Scan.Offers.ordinary l = (search l).2 := by
    cases l <;> exact ⟨rfl,rfl⟩
  have tail : FixedSegment image h (Eq t) v (search l).1 (search l).2 := by
    rw [← bounds.1, ← bounds.2]
    simpa only [Nat.add_zero] using span.fixed.bind (b' := 0) (o' := 0)
      (fun w (hw : w = t) => FixedSegment.next (post := Eq t) hw.symm)
  obtain ⟨b,o⟩ := accounting l
  refine ⟨t,qs,rs,full.report extra_safe,full.frame,?_,frontCalls.trans searchCalls,allowed⟩
  rw [← b, ← o, Nat.add_sub_cancel]
  exact front.bind fun w eq => by cases eq; exact tail

theorem ht_report_with_timed_frame {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : Tables s)
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧ Preserved s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) ∧
      TimedCalls h image s t qs := by
  obtain ⟨t,qs,rs,rep,frame,price,trace,_⟩ := ht_report_with_builder_permissions req tab h lower
  exact ⟨t,qs ++ rs,rep,frame,price,trace⟩

theorem ht_report_with_timed_calls {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : Tables s)
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) ∧
      TimedCalls h image s t qs := by
  obtain ⟨t,qs,rep,_,price,trace⟩ := ht_report_with_timed_frame req tab h lower
  exact ⟨t,qs,rep,price,trace⟩

/-- A successful HT report continues to the following stage with the same call list. -/
theorem ht_report_through_handoff {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : Tables s)
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧ Tables t ∧
      TimedCalls h image s t qs ∧
      (t.getReg .x10 = 1 → ∃ v, Following extra old decoded p n k l v ∧ Tables v ∧
        TimedCalls h image s v qs ∧ FixedSegment image h (Eq v) s
          (rowCost l).1 ((rowCost l).2 - 3082492 + handoffCost l)) := by
  obtain ⟨t,qs,rep,keep,body,trace⟩ := ht_report_with_timed_frame req tab h lower
  have tables := keep.counts tab
  refine ⟨t,qs,rep,tables,trace,?_⟩
  intro hit
  obtain ⟨v,_,_,_,run,_,cost,handoff,following,_⟩ := SignerLog.Scan.PathWindow.report req rep hit
  have price : FixedSegment image h (Eq v) t 0 (handoffCost l) :=
    (FixedSegment.steps run (FixedSegment.next (post := Eq v) rfl)).weaken le_rfl
      (by simpa only [Nat.add_zero] using cost.trans (handoff_cost _ _))
  refine ⟨v,following,handoff_tables handoff tables,?_,?_⟩
  · simpa only [List.append_nil] using trace.trans (Price.TimedCalls.of_steps run)
  · simpa only [Nat.add_zero] using body.bind (fun _ eq => by cases eq; exact price)

theorem built_with_calls {A : Word → Prop} {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ (u v : MachineState) (qs : List Query),
      LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) ∧ PrefixCalls h image s v qs := by
  obtain ⟨u,v,qs,entry,built,price,trace⟩ := built_with_timed_calls req h
  exact ⟨u,v,qs,entry,built,price,trace.toPrefixCalls⟩

theorem ht_report_with_calls {old decoded : MachineState} {n k : ℕ}
    (req : Request extra old decoded p n k l s) (tab : allCounts (Signer.Scan.Bitmap.mem s))
    (h : Hash) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) ∧
      PrefixCalls h image s t qs := by
  obtain ⟨t,qs,report,price,trace⟩ := ht_report_with_timed_calls req tab h lower
  exact ⟨t,qs,report,price,trace.toPrefixCalls⟩

#print axioms permitted_off_message
#print axioms built_with_permitted_calls
#print axioms ht_report_with_builder_permissions
#print axioms built_with_timed_calls
#print axioms ht_report_with_timed_frame
#print axioms ht_report_with_timed_calls
#print axioms ht_report_through_handoff
#print axioms ht_report_with_calls

end Alias29.U2752.LogCap
