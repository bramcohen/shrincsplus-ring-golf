import SignLogLowerReturnBuild2752
import SignLogCapIssueLoop2752
import SignLogRetainedBatch2752
import Uniform2752ReaderPlaceLayers

/-! Actual builder inputs and output words. See ReaderStageInputs2752 and ReaderBuilderBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request)
open Alias29.U2752.LogHeap.Logical (leaves source)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open LowerLeaf (seedWords ResultLeaf)
open Alias29.Images.Tree (seed128)
open Uniform2752.Reader.PlaceLayers (treesL)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

private theorem builderInputs_of_request {x : Paid} {d s : MachineState}
    {l : Layer} (req : Request retryExtra x.old d x.p x.n x.k l s) :
    seedWords s = seed128 x.sk ∧
    (s.getReg .x11).toNat = treeNumber x.p l ∧
    treeNumber x.p l < treesL (LowerLeaf.layer l) := by
  refine ⟨?_,?_,?_⟩
  · have key := (Alias29.Images.StartupGuard.initial_inputs SignerLog.sub x.sk x.m rfl rfl
      SignerLog.layout_ok SignerLog.size_lt_limit).key
    have same (q : Word) (hq : q = 16 ∨ q = 24) : s.getMem q = x.entry.getMem q :=
      (req.extra q (.inl (.inr (.inl hq)))).trans (x.scan.carry.seed q hq)
    have hi : s.getMem 24 = x.sk.extractLsb' 192 64 :=
      (same 24 (.inr rfl)).trans (key 3 (by decide))
    have lo : s.getMem 16 = x.sk.extractLsb' 128 64 :=
      (same 16 (.inl rfl)).trans (key 2 (by decide))
    rw [seedWords,hi,lo,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=192) rfl]
    rfl
  · rw [req.treeIndex,req.fields 4320 (by unfold Attached.Route.Fields; decide),
      BitVec.toNat_ushiftRight,packed_pos req.coords,Nat.shiftRight_eq_div_pow]
    have := x.p.1.isLt
    have := x.p.2.1.isLt
    have := x.p.2.2.1.isLt
    cases l <;> simp only [treeNumber,Keys.pos,Attached.Route.shift] <;> omega
  · have := x.p.2.1.isLt
    have := x.p.2.2.1.isLt
    have := x.p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,LowerLeaf.layer] <;> omega

theorem StageReturn.builderInputs {x : Paid} {d s t : MachineState}
    {l : Layer} (a : StageReturn x d l s t) :
    seedWords s = seed128 x.sk ∧
    (s.getReg .x11).toNat = treeNumber x.p l ∧
    treeNumber x.p l < treesL (LowerLeaf.layer l) :=
  builderInputs_of_request (x := x) a.req

theorem Entry.builderInputs {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} (entry : Entry x d w l y u s) :
    seedWords s = seed128 x.sk ∧
    (s.getReg .x11).toNat = treeNumber x.p l ∧
    treeNumber x.p l < treesL (LowerLeaf.layer l) :=
  builderInputs_of_request (x := x) entry.req

variable {h : Hash} {l : Layer} {s t : MachineState} {f : ℕ}

theorem Builder.sourceResult {qs : List Query} (q : Builder h l s t qs)
    (hf : f < leaves l) :
    ∃ a b, ResultLeaf l h a b (seedWords s) (s.getReg .x11) (f/12) (f%12) ∧
      ∀ k, k < 9 → t.getMem (source f k) =
        b.getMem (LeafMark.triples (12*(f/12)+f%12) + BitVec.ofNat 64 (8*k)) := by
  obtain ⟨u,enter,built⟩ := q.cut
  obtain ⟨hg,hi⟩ := groupedLeaf hf
  obtain ⟨start,finish,_,group,_,_,_,fx,st⟩ := built.cuts _ hg
  obtain ⟨_,_,_,bat⟩ := group.trace
  have key : start.getMem 24 ++ start.getMem 16 = seedWords s := by
    rw [fx 24 (.inl (by decide)),fx 16 (.inl (by decide)),
      enter.mem 24 (by decide) (by decide),enter.mem 16 (by decide) (by decide)]
    rfl
  rw [key,enter.kept .x11 (by decide)] at bat
  obtain ⟨a,b,result,words⟩ := selectBatch bat (Nat.zero_le _) hi
  refine ⟨a,b,result,?_⟩
  intro k hk
  rw [groupedAddress hf hk]
  exact (st.word hi hk).trans (words k hk)

#print axioms StageReturn.builderInputs
#print axioms Entry.builderInputs
#print axioms Builder.sourceResult
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
