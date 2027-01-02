import ReaderHT3InputTag2752
import ReaderLinkInverseFrame2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

open _root_.Uniform2752.Reader.PM.UpperWalk
open _root_.Uniform2752.Reader.PlaceLayers (cls treesL allTrees)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (cls_endpoint endpointClass scheduled_terminal_of_undo)
open _root_.Uniform2752.Reader.Program (queryList)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau leaves q_end project endpoint)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.Shortage (Ans)
namespace Inverse
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot
  (inputLeaves_eq_shifted_scanInput tau_shift_eq_reference)
open _root_.Uniform2752.Reuse.Mask.LogRows (scanInput rec3 Opp J_HT3 topCyl topRead)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open _root_.Alias29.U2752 (legacy2752)


open _root_.Uniform2752.Reader.Program (queryList_bind)
open _root_.Uniform2752.Asked (calls)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (map_calls)
open PopulationScope (domain bank)
open RiscvZkvm.Rv64 OracleComp
set_option synthInstance.maxSize 35000
set_option maxRecDepth 24000

theorem scan_input (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (r : RawTable) (H : Hash) (sk : SecretKey) (y : domain a Q → Ans)
    (coeff : TopReplay.CoeffAt sk r H) :
    inputLeaves H sk = scanInput (tau (bank a Q) 3 0 (inverseTable (bank a Q) r H y)) := by
  have sch : TopReplay.Scheduled r H H := fun _ _ _ _ => rfl
  have tag := inputLeaves_eq_shifted_scanInput a Q (undo r H (domain a Q)) (fun _ => 0)
    coeff sch (fun _ _ => rfl)
  rw [tau_shift_eq_reference a Q _ _ 3 0 (by decide)] at tag
  refine tag.trans (congrArg scanInput ?_)
  funext i j
  exact (at_endpoint (bank a Q) r H y 3 0 (by decide) (by decide) i j).symm

theorem scan_calls (H : Hash) (sk : SecretKey) {q : Query}
    (seen : q ∈ calls H (_root_.Alias29.U2752.Top.fullPass (inputLeaves H sk))) :
    q ∈ queryList H (Exposure.diagnose sk) := by
  rw [Exposure.diagnose,queryList_bind,List.mem_append]
  left
  rw [_root_.Alias29.U2752.Top.root,queryList_bind,List.mem_append]
  right
  rw [map_calls]
  exact seen

theorem scan_label {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (y : D → Ans)
    {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d w : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d w)
    (tag : inputLeaves x.h x.sk = scanInput (tau hb 3 0 y))
    (agree : ∀ j : J_HT3 D, j.val.val ∈ calls x.h (_root_.Alias29.U2752.Top.fullPass (inputLeaves x.h x.sk)) →
      y j.val = x.h j.val.val) :
    ∃ b : Opp 3, rec3 hb (paidBase hb input) y = some b ∧
      ∀ i, (b i).val = _root_.Alias29.U2752.Signer.Scan.HT3.label d i.val := by
  have lt (n : ℕ) : _root_.Alias29.U2752.Signer.Scan.HT3.label d n < 2^128 := by
    unfold _root_.Alias29.U2752.Signer.Scan.HT3.label _root_.Alias29.U2752.Signer.Scan.HT3.value
    have h₁ := (d.getMem (_root_.Alias29.U2752.Signer.Scan.HT3.ptr (_root_.Alias29.U2752.Signer.Scan.HT3.sibling n 0))).isLt
    have h₂ := (d.getMem (_root_.Alias29.U2752.Signer.Scan.HT3.ptr (_root_.Alias29.U2752.Signer.Scan.HT3.sibling n 0) + 8)).isLt
    omega
  let b : Opp 3 := fun i => ⟨_root_.Alias29.U2752.Signer.Scan.HT3.label d i.val,lt _⟩
  let t := tau hb 3 0 y
  have hit : (topCyl hb t).success (topRead t x.h) b :=
    ⟨x,d,w,launch,tag,rfl,fun _ => rfl⟩
  refine ⟨b,(topCyl hb t).select_of_success (v := fun j => y j.val) hit ?_,fun _ => rfl⟩
  intro j val known
  unfold topRead at known
  split_ifs at known with mem
  · cases known
    apply agree j
    rw [tag]
    exact mem
  · cases known

#print axioms scan_input
#print axioms scan_calls
#print axioms scan_label
end Inverse
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
