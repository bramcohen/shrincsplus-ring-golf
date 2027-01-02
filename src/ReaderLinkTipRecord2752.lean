import ReaderLinkTipTrace2752
import ReaderPaidCylinder2752

noncomputable section
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.U2754.Images (Bank)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer lower resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Picked row cursor depth)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent parentDigit)
open Alias29.U2752.SignerLog (image)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (stop successPC missPC readTarget rowIndex)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue
  (Prefix TracePrefix Endpoint TreePath treeRun replay glue glue_left glue_right end_unique)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch Entry TaggedLeaf Builder Shared SeekEntry CallSide)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ shape_zero links_zero)
open Alias29.U2752.LogHeap.Logical.Traverse
  (FinishRun Won ValidTag judgeIndex treeNumber zeroArchive PaidRow heapPaid
   entry_callbackPaid togetherPaid cut_avoids_result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (layoutDeep UpperFacts OwnerFacts)
open Uniform2752.Reuse.Mask.LogRows
  (Calls Cylinders Paid Tri Opp Cell leaves fullBlock taggedInputs
   paidVisit PaidVisits SeparateVisits Ut₀ Us₀ Ub₀ Uo₀
   recordedTop recordedSuffix recordedBranch extend_zero tagged_source tree_at_row)
open Uniform2752.GiveUp.LogRows (addr digit upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.Reader.Prep.Measure.Owner (prefix_unique prefix_drop)
open Uniform2752.Reader.FocusedOwner (E focusedCalls focusedOwnerFacts)
open Short2755.Primary.RootGame.FitsCert (Tail Branch)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

open Alias29.U2752.LogHeap.Logical.Traverse.TipTrace (finishExact callback_tag)
open Alias29.U2752.LogHeap.Logical.Upper (Loaded load)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.LowerFrames (choose)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)

theorem paidHit.tip_record {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l t c r b) {j : PaidCell D p l} {v : Ans}
    (reply : r j = some v) :
    let I := taggedInputs (layerNumber l) p t
    w0 j.val.val % 65536 = 4096 * choose l 0 1 2 + 512 ∨ w0 j.val.val % 256 = 4 ∨
      ∃ (f : Fin 1024) (n : Fin 8) (k : PaidCell D p l) (x : Ans),
        k.val.val = (Atom.first f n).query (load I) (layerNumber l) p ∧ r k = some x ∧
        (j.val.val = k.val.val ∨
          j.val.val = (Atom.again f n x).query (load I) (layerNumber l) p) := by
  intro I
  obtain ⟨h,a,G,qs,z,start,run,cov,rfl,_⟩ := record
  have mem : j.val.val ∈ qs := by
    by_contra absent
    simp [seenMap,absent] at reply
  have origin := start
  obtain ⟨x,d,w,u,o,v₀,y,bs,launch,entry,rfl,same,carry,tag,build,shared,ready⟩ := start
  have loaded : Loaded l I p := by
    refine ⟨?_,shared.2.2⟩
    change (BitVec.ofNat 64 (upperDigits p (layerNumber l).castSucc)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Uniform2752.GiveUp.LogRows.upper_bound p _)]
  obtain ⟨caller,_⟩ := ready.caller shared entry.req.pad
  obtain ⟨_,rs,_,next,reads⟩ :=
    finishExact x.h loaded ready.seek caller
      (fun _ fr => callback_tag entry _ (ready.frame.trans fr)) (shape_zero l) rfl (links_zero l)
  obtain ⟨_,trace,_⟩ := replayed_hit p l t c origin run next (fun _ _ => rfl)
  rw [← trace] at reads
  rcases reads j.val.val mem with join | offer | ⟨f,n,hf,eq⟩
  · exact .inl join
  · exact .inr (.inl offer)
  · obtain ⟨k,hk⟩ := cov _ hf
    refine .inr (.inr ⟨f,n,k,x.h k.val.val,hk,?_,?_⟩)
    · have memK : k.val.val ∈ qs := by rw [hk]; exact hf
      simp only [seenMap,if_pos memK]
    · rw [hk]
      exact eq

#print axioms paidHit.tip_record
end Uniform2752.Reader.PaidCylinder
end
