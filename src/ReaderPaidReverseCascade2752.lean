import ReaderPaidChain2752
import ReaderPaidReceiptCascade2752

/-! See ReaderPaidReverseCascade2752.md. -/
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

private theorem recoverSelection {J : Type} {n : ℕ} (C : Cylinders J n)
    {v : J → Ans} {b : Opp n} (h : C.select v = some b) :
    ∃ r, C.success r b ∧ Cylinders.matchesBlock r v := by
  unfold Cylinders.select at h
  split at h
  · rename_i yes
    rw [← Option.some.inj h]
    exact yes.choose_spec
  · contradiction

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

theorem paidStep_of_selected (l : Layer)
    (c : Fin (newCT (layerNumber l).succ.val)) (b : Opp (layerNumber l).val)
    (i : Fin (leaves (layerNumber l).val)) (idx : row x.p l = i.val)
    (selected :
      let y := shift a Q seed u.posteriorOrdinary
      (paidCylinders (D := domain a Q) x.p l
        (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) y) c).select
          (fun j => y j.val) = some b) :
    PaidStep x d w l c.val ((b i).val % newCT (layerNumber l).val) := by
  intro before caller entry target
  obtain ⟨r,record,matched⟩ := recoverSelection _ selected
  obtain ⟨hit,out⟩ := fitted_entry_success_of_matched a Q u seed launch entry coeff sch
    direct (endpoints l) target record matched
  exact ⟨hit,out i idx⟩

theorem ringCut_of_rec0 (I : Input legacy2752.sizes .sign)
    (arr : Arrived x.t x.h w) (b₃ : Opp 3)
    (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (first : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val)
    (b₀ : Opp 0)
    (last : rec0 (bank a Q) (paidBase (bank a Q) I) x.p.2
      (shift a Q seed u.posteriorOrdinary) = some b₀) :
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 =
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary)).val := by
  let hb := bank a Q
  let C := paidBase hb I
  let y := shift a Q seed u.posteriorOrdinary
  change rec0 hb C x.p.2 y = some b₀ at last
  obtain ⟨suffixOn,_⟩ := Step.next_some_clear hb (branch hb C) C.ht0 rfl last
  change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
    x.p.2.2 y).isSome = true at suffixOn
  obtain ⟨b₁,sel₁⟩ := Option.isSome_iff_exists.mp suffixOn
  obtain ⟨topOn,_⟩ := Step.next_some_clear hb (suffix hb C) C.ht1 rfl sel₁
  change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
    x.p.2.2.2 y).isSome = true at topOn
  obtain ⟨b₂,sel₂⟩ := Option.isSome_iff_exists.mp topOn
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  have owner := (clear_ownerCarry_of_rec0 hb C y x.p last).2
  rw [owner]
  have step := paidStep_of_selected a Q u seed launch coeff sch direct endpoints
  refine ringCut_of_paidSteps launch arr first
    (step .ht2 c₂ b₂ x.p.2.2.1 rfl ?_)
    (step .ht1 c₁ b₁ x.p.2.1 rfl ?_)
    (step .ht0 c₀ b₀ x.p.1 rfl ?_)
  · have tag₂ : (top hb C).tag hb x.p.2.2.2 y =
        some (x.p.2.2.2,tau hb 2 x.p.2.2.2.val y,c₂) := by
      change (rec3 hb C y).map _ = _
      rw [initial] <;> rfl
    rw [Step.next, tag₂, Option.bind_some] at sel₂
    exact sel₂
  · have tag₁ : (suffix hb C).tag hb x.p.2.2 y =
        some (x.p.2.2,tau hb 1 (treeNumber x.p .ht1) y,c₁) := by
      change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
        x.p.2.2.2 y).map _ = _
      rw [sel₂] <;> rfl
    rw [Step.next, tag₁, Option.bind_some] at sel₁
    exact sel₁
  · have tag₀ : (branch hb C).tag hb x.p.2 y =
        some (x.p.2,tau hb 0 (treeNumber x.p .ht0) y,c₀) := by
      change ((suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select)
        x.p.2.2 y).map _ = _
      rw [sel₁] <;> rfl
    rw [rec0, Step.next, tag₀, Option.bind_some] at last
    exact last

#print axioms paidStep_of_selected
#print axioms ringCut_of_rec0
end
end Uniform2752.Reader.Prep.Measure.Snapshot
