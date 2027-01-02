import ReaderLinkKeyPayment2752
import ReaderPaidCylinder2752
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.U2754.Images (Bank)
open Alias29.U2752 (legacy2752 SignerLog)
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


open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout.Exposure
  (noKey)
open _root_.Alias29.U2752.MaskClasses (hG G2752 inG kindRow htOfKind offerAddr2752 offerOf_class placeOf)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classifyWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0 permitted_of_some)
open _root_.Alias29.U2752.OfferClass (offerOf)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)

theorem word_no_key {q : Query}
    (n : (unpackWord q.2 0).toNat ≠ 0x80003200)
    (m : (unpackWord q.2 0).toNat % 2^33 ≠ 0x80003a00) : noKey q := by
  unfold noKey classifyQuery
  split_ifs <;> try exact ⟨by simp,by simp,by simp⟩
  simp only [classifyWords,if_neg n,if_neg m]
  split_ifs <;> simp

theorem header_no_key {q : Query} (ok : w0 q % 4096 = 0 ∨ w0 q % 256 = 1) :
    noKey q := by
  unfold w0 at ok
  exact word_no_key (by omega) (by omega)

theorem key_none {q : Query} (key : ¬ noKey q) : row2752 q = none := by
  apply hG
  change inG (classifyQuery q)
  unfold noKey at key
  by_contra bad
  apply key
  exact ⟨fun e => bad (by rw [e]; trivial),fun e => bad (by rw [e]; trivial),
    fun e => bad (by rw [e]; trivial)⟩

theorem paid_allowed {p : Place} {l : Layer} {qs : List Query} (paid : heapPaid p l qs) :
    Alias29.U2752.LogHeap.Logical.Traverse.heapAllowed p l qs := by
  intro q mem
  have rowQ := (paid q mem).2
  refine permitted_of_some ?_ rowQ
  intro bad
  unfold w0 at bad
  have cl : classifyQuery q = .framed ∨ classifyQuery q = .other := by
    unfold classifyQuery
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
    · rw [bad]
      exact .inr rfl
  have off : offerOf q = none := by
    cases eq : offerOf q with
    | none => rfl
    | some x =>
      obtain ⟨k,hk⟩ := offerOf_class eq
      rcases cl with e|e <;> rw [e] at hk <;> cases hk
  unfold row2752 kindRow offerAddr2752 at rowQ
  rcases cl with e|e <;> rw [e,off] at rowQ <;> cases rowQ
theorem builder_no_key {x : Paid} {d w u o v : MachineState} {l : Layer} {y : ℕ}
    {bs : List Query} (entry : Entry x d w l y u o) (build : Builder x.h l o v bs)
    {q : Query} (mem : q ∈ bs) : noKey q := by
  obtain ⟨t,r,rs,i,b,lead,_,inner⟩ :=
    SignerLog.Scan.TargetStages.Retry.A5.buildOne x.h entry.req.pc entry.req.base entry.req.link
  obtain ⟨_,_,tr₁,_⟩ := build.path
  obtain ⟨_,_,tr₂,_⟩ := b.path
  have eq := Alias29.U2752.LowerLeaf.traceLength tr₁ tr₂ (build.length.trans b.length.symm)
  rw [eq] at mem
  have pc : r.pc = Alias29.U2752.LowerLeaf.base l := lead.pc.trans (by cases l <;> rfl)
  have sp : r.getReg .x2 = 0x18d0 := (lead.kept _ (by decide)).trans entry.req.base
  exact header_no_key
    ((Alias29.U2752.LowerLeaf.installedHeaders (.top 0) pc pc sp sp rfl rfl inner inner
      b.length b.length).2 q mem).2

#print axioms word_no_key
#print axioms header_no_key
#print axioms key_none
#print axioms paid_allowed
#print axioms builder_no_key
end Uniform2752.Reader.PaidCylinder
