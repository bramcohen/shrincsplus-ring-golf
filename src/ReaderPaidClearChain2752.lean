import ReaderPaidClearEntry2752

/-! See ReaderPaidClearEntry2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752 (legacy2752)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.SignerLog.Scan.TargetStages (readTarget)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Uniform2752.Reader.PaidCylinder (paidBase paidBase_covers)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reuse.Mask.LogRows
  (Cylinders rec3 rec0 clear_ownerCarry_of_rec0 outCarry ownerCarry top suffix branch Step tau leaves Opp q_end)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (PaidStep ringCut_of_paidSteps)
open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Alias29.U2752.Signer.Scan.Attached.Route (row)
open Alias29.U2754.Images (RawTable)
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reader.PaidCylinder (paidCylinders)

open Alias29.U2752.MaskClasses (row2752 kindRow offerAddr2752 htOfKind placeOf)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.OfferClass (offerOf)
open Alias29.U2752.LogHeap.Logical.Traverse (PaidRow)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
  (Chain HandedAt search input)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Entry)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open Alias29.U2752.SignerLog.Scan.TargetStages (successPC)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.PaidCylinder (PaidCell paid_record_with_rows matches_seenMap)
open Uniform2752.Reuse.Mask.LogRows (paidVisit fullBlock)

open Uniform2752.Reuse.Mask.LogRows (clearAt)

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w : MachineState}
    (launch : Launch x d w)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)

include launch coeff sch direct endpoints


theorem ringCut_of_clearAt (I : Input legacy2752.sizes .sign)
    (arr : Arrived x.t x.h w) (b₃ : Opp 3)
    (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (first : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) x.p
      (shift a Q seed u.posteriorOrdinary)) :
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 =
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary)).val := by
  let hb := bank a Q
  let C := paidBase hb I
  let y := shift a Q seed u.posteriorOrdinary
  have chain₂ : Chain x d w .ht2 w := .top arr
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  have tag₂ : (top hb C).tag hb x.p.2.2.2 y =
      some (x.p.2.2.2,tau hb 2 x.p.2.2.2.val y,c₂) := by
    change (rec3 hb C y).map _ = _
    rw [initial] <;> rfl
  obtain ⟨s₂,t₂,z₂,b₂,hand₂,selected₂,output₂⟩ :=
    handoff_of_clear_entry a Q u seed launch coeff sch direct endpoints chain₂ c₂ (by
      intro caller entry
      have eq : caller = w := entry.prior
      exact (congrArg readTarget eq).trans first) (by
      intro bad
      exact clear.2.2 ⟨Option.isSome_iff_exists.mpr ⟨_,initial⟩,_,_,tag₂,bad⟩)
  have sel₂ : (top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select) x.p.2.2.2 y =
      some b₂ := by
    rw [Step.next, tag₂, Option.bind_some]
    exact selected₂
  have chain₁ := Chain.mid chain₂ hand₂
  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  have tag₁ : (suffix hb C).tag hb x.p.2.2 y =
      some (x.p.2.2,tau hb 1 (treeNumber x.p .ht1) y,c₁) := by
    change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
      x.p.2.2.2 y).map _ = _
    rw [sel₂] <;> rfl
  obtain ⟨s₁,t₁,z₁,b₁,hand₁,selected₁,output₁⟩ :=
    handoff_of_clear_entry a Q u seed launch coeff sch direct endpoints chain₁ c₁ (by
      intro caller entry
      rcases entry.target with ⟨bad,_⟩ | eq
      · cases bad
      · exact eq.trans (output₂ x.p.2.2.1 rfl)) (by
      intro bad
      exact clear.2.1 ⟨Option.isSome_iff_exists.mpr ⟨_,sel₂⟩,_,_,tag₁,bad⟩)
  have sel₁ : (suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select) x.p.2.2 y =
      some b₁ := by
    rw [Step.next, tag₁, Option.bind_some]
    exact selected₁
  have chain₀ := Chain.low chain₁ hand₁
  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  have tag₀ : (branch hb C).tag hb x.p.2 y =
      some (x.p.2,tau hb 0 (treeNumber x.p .ht0) y,c₀) := by
    change ((suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select)
      x.p.2.2 y).map _ = _
    rw [sel₁] <;> rfl
  obtain ⟨s₀,t₀,z₀,b₀,hand₀,selected₀,output₀⟩ :=
    handoff_of_clear_entry a Q u seed launch coeff sch direct endpoints chain₀ c₀ (by
      intro caller entry
      rcases entry.target with ⟨bad,_⟩ | eq
      · cases bad
      · exact eq.trans (output₁ x.p.2.1 rfl)) (by
      intro bad
      exact clear.1 ⟨Option.isSome_iff_exists.mpr ⟨_,sel₁⟩,_,_,tag₀,bad⟩)
  have sel₀ : rec0 hb C x.p.2 y = some b₀ := by
    rw [rec0, Step.next, tag₀, Option.bind_some]
    exact selected₀
  have owner := (clear_ownerCarry_of_rec0 hb C y x.p sel₀).2
  rw [owner]
  exact ⟨⟨_,_,s₀,t₀,z₀,chain₀,hand₀⟩,output₀ x.p.1 rfl⟩

#print axioms ringCut_of_clearAt
end
end Uniform2752.Reader.Prep.Measure.Snapshot
