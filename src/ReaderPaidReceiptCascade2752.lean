import ReaderSnapshotFrameCarry2752
import ReaderMeasureDescent2752

/-! Tie a successful receipt's paid searches to the three shifted reader selectors. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752 (legacy2752 SignerLog)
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

theorem top_record_of_fitted_launch (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (sameHash : x.h = trial.h)
    (tagged : inputLeaves x.h x.sk = scanInput
      (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))) :
    ∃ b : Opp 3, rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b ∧
      readTarget w = (outCarry 3 (by decide) b x.p.2.2.2).val := by
  let y := shift a Q seed u.posteriorOrdinary
  have agree (j : J_HT3 (domain a Q)) : y j.val = x.h j.val.val := by
    rw [show y j.val = u.reference (bank a Q) j.val.val from shift_topCell_eq_reference a Q u seed j,
      ← ref.direct _ (topCell_direct j), sameHash]
    obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
    exact (DirectGate.read attached keep (bank a Q)
      (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) (topCell_direct j)).symm
  obtain ⟨b,selected,carry⟩ := paidBase_covers (bank a Q) (tau (bank a Q) 3 0 y)
    launch tagged (fun j => y j.val) (fun j _ => agree j)
  exact ⟨b,selected,carry⟩

theorem paid_receipt_cascade (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w ring : MachineState} (launch : Launch x d w)
    (cut : RingCut x d w ring)
    (sameHash : x.h = trial.h) (coeff : CoeffAt x.sk src.raw x.h)
    (sch : Scheduled src.raw src.hash x.h)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (b₃ : Opp 3)
    (initial : rec3 (bank a Q) (paidBase (bank a Q) I)
      (shift a Q seed u.posteriorOrdinary) = some b₃)
    (launchCarry : readTarget w = (outCarry 3 (by decide) b₃ x.p.2.2.2).val) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    ∃ b : Opp 0,
      rec0 (bank a Q) C x.p.2 y = some b ∧ clearAt (bank a Q) C x.p y ∧
        (ownerCarry (bank a Q) C x.p y).val = (result x .ht0).2.2 := by
  intro y C
  let hb := bank a Q
  let c₂ := outCarry 3 (by decide) b₃ x.p.2.2.2
  obtain ⟨_,s₂,_,search₂,one₂⟩ := ReturnChoice.Source.ringSearches cut .ht2
  have caller₂ : s₂ = w := search₂.entry.prior
  have target₂ : readTarget s₂ = c₂.val := (congrArg readTarget caller₂).trans launchCarry
  obtain ⟨_,b₂,record₂,match₂,output₂⟩ :=
    paid_record_of_fitted_search a Q u seed src fit ref fixed launch search₂ one₂
      sameHash coeff sch c₂ target₂ (endpoints .ht2)
  have sel₂ : (top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select) x.p.2.2.2 y =
      some b₂ := by
    have tag₂ : (top hb C).tag hb x.p.2.2.2 y =
        some (x.p.2.2.2,tau hb 2 x.p.2.2.2.val y,c₂) := by
      change (rec3 hb C y).map _ = _
      rw [initial] <;> rfl
    rw [Step.next, tag₂, Option.bind_some]
    exact Cylinders.select_of_success _ record₂ match₂

  let c₁ := outCarry 2 (by decide) b₂ x.p.2.2.1
  obtain ⟨_,s₁,_,search₁,one₁⟩ := ReturnChoice.Source.ringSearches cut .ht1
  have target₁ : readTarget s₁ = c₁.val := by
    rcases search₁.entry.target with ⟨impossible,_⟩ | carry
    · cases impossible
    · exact carry.trans (output₂ x.p.2.2.1 rfl)
  obtain ⟨_,b₁,record₁,match₁,output₁⟩ :=
    paid_record_of_fitted_search a Q u seed src fit ref fixed launch search₁ one₁
      sameHash coeff sch c₁ target₁ (endpoints .ht1)
  have sel₁ : (suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select) x.p.2.2 y =
      some b₁ := by
    have tag₁ : (suffix hb C).tag hb x.p.2.2 y =
        some (x.p.2.2,tau hb 1 (treeNumber x.p .ht1) y,c₁) := by
      change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
        x.p.2.2.2 y).map _ = _
      rw [sel₂] <;> rfl
    rw [Step.next, tag₁, Option.bind_some]
    exact Cylinders.select_of_success _ record₁ match₁

  let c₀ := outCarry 1 (by decide) b₁ x.p.2.1
  obtain ⟨_,s₀,_,search₀,one₀⟩ := ReturnChoice.Source.ringSearches cut .ht0
  have target₀ : readTarget s₀ = c₀.val := by
    rcases search₀.entry.target with ⟨impossible,_⟩ | carry
    · cases impossible
    · exact carry.trans (output₁ x.p.2.1 rfl)
  obtain ⟨_,b₀,record₀,match₀,output₀⟩ :=
    paid_record_of_fitted_search a Q u seed src fit ref fixed launch search₀ one₀
      sameHash coeff sch c₀ target₀ (endpoints .ht0)
  have sel₀ : rec0 hb C x.p.2 y = some b₀ := by
    have tag₀ : (branch hb C).tag hb x.p.2 y =
        some (x.p.2,tau hb 0 (treeNumber x.p .ht0) y,c₀) := by
      change ((suffix hb C).next hb (fun d t c => ((C.ht1 d).successes t c).select)
        x.p.2.2 y).map _ = _
      rw [sel₁] <;> rfl
    rw [rec0, Step.next, tag₀, Option.bind_some]
    exact Cylinders.select_of_success _ record₀ match₀
  obtain ⟨clear,owner⟩ := clear_ownerCarry_of_rec0 hb C y x.p sel₀
  refine ⟨b₀,sel₀,clear,?_⟩
  change (ownerCarry hb C x.p y).val = _
  rw [owner]
  exact (output₀ x.p.1 rfl).symm

#print axioms top_record_of_fitted_launch
#print axioms paid_receipt_cascade

end
end Uniform2752.Reader.Prep.Measure.Snapshot
