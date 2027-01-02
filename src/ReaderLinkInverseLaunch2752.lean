import ReaderLinkInverseTop2752
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open Exposure
open _root_.Alias29.U2752.Verifier.Leaf (Packet)

open _root_.Alias29.Images
set_option synthInstance.maxSize 35000



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (first_ask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (rawScope)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)


open PoolReadout (secret)



open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp Cylinders)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)


open _root_.Uniform2752.Reader.PlaceLayers (cls treesL)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau)
open _root_.Uniform2752.Reader.PM


open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)


open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (topCell_direct)
open _root_.Uniform2752.Asked (calls)
open _root_.Uniform2752.Reuse.Mask.LogRows (scanInput rec3 J_HT3 top Step)
open RiscvZkvm.Rv64

def finalHash : Hash := extend (domain a Q) ∅ (S.B.lastTable w.val i j)

theorem final_cell (d : domain a Q) :
    S.finalHash w i j d.val = S.linkHash w i j d.val := by
  rw [finalHash,Draw.lastTable,dif_pos w.property]
  simp only [extend,dif_pos d.property]
  rfl

theorem actual_input :
    inputLeaves (S.finalHash w i j) (key i j) =
      scanInput (tau (bank a Q) 3 0 (S.inverseAt w i j)) := by
  letI := S.memberTab
  let r := PoolReadout.raw (S.readout.index (w.val,i,j)).1
  have coeff : TopReplay.CoeffAt (key i j) r (S.finalHash w i j) := by
    unfold r
    rw [← memberRaw S.rows Q (sites a Q) S.back S.readout (w.val,i,j) w.property]
    exact installedCoeff S.rows Q (sites a Q) S.back w i j
  refine (Inverse.scan_input a Q r _ _ (S.tableAt w) coeff).trans (congrArg scanInput ?_)
  refine Inverse.same_tau (bank a Q) r (S.finalHash w i j) (S.linkHash w i j)
    (S.tableAt w) (S.tableAt w) ?_ 3 0 (by decide) (by decide)
  intro q c tag
  exact S.final_cell w i j ⟨q,bank a Q (UpperWalk.bank (UpperWalk.step tag))⟩

variable (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))

include eq in
theorem inverse_scan_word (d : J_HT3 (domain a Q))
    (seen : d.val.val ∈ calls (S.finalHash w i j)
      (_root_.Alias29.U2752.Top.fullPass (inputLeaves (S.finalHash w i j) (key i j)))) :
    S.inverseAt v k l d.val = S.finalHash w i j d.val.val := by
  letI := S.memberTab
  have vis := frame_visible (Q := Q) (Y := S.B) S.readout (w.val,i,j) (v.val,k,l) eq
    d.val (by
      intro hidden
      apply (mem_filter.mp hidden).2.1
      apply (all_used secret (S.readout.index (w.val,i,j)).1
        (lastTableAt S.B (w.val,i,j)) d.val.val).mpr
      rw [S.readout.secretAt]
      exact ⟨d.val.property,.inr (Inverse.scan_calls _ _ seen)⟩)
  have swap : S.finalHash w i j d.val.val = S.finalHash v k l d.val.val := by
    simp only [finalHash,extend,dif_pos d.val.property]
    exact vis
  have dir := topCell_direct d
  exact (Inverse.at_direct (bank a Q) (PoolReadout.raw (S.readout.index (v.val,k,l)).1) (S.linkHash v k l) (S.tableAt v) d.val dir).trans
    ((S.word_at_cell v k l d.val).symm.trans ((S.direct_word v k l dir).symm.trans
      ((S.final_cell v k l d.val).symm.trans swap.symm)))

include eq in
theorem inverse_rec3 {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u)
    (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) :
    rec3 (bank a Q) (paidBase (bank a Q) input) (S.inverseAt w i j) =
      rec3 (bank a Q) (paidBase (bank a Q) input) (S.inverseAt v k l) := by
  have tag : inputLeaves x.h x.sk = scanInput (tau (bank a Q) 3 0 (S.inverseAt w i j)) := by
    rw [hash,sk,S.actual_input]
  have other := tag.trans (congrArg scanInput
    (S.inverse_tau w i j v k l eq 3 0 (by decide) (by decide)))
  obtain ⟨b,bb,hb⟩ := Inverse.scan_label (bank a Q) input _ launch tag (by
    rw [hash,sk]
    exact S.inverse_scan_word w i j w i j rfl)
  obtain ⟨c,cc,hc⟩ := Inverse.scan_label (bank a Q) input _ launch other (by
    rw [hash,sk]
    exact S.inverse_scan_word w i j v k l eq)
  have same : b = c := funext fun n => Fin.ext ((hb n).trans (hc n).symm)
  rw [bb,cc,same]

include eq in
theorem inverse_top_tag {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u)
    (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) (z : Fin 412) :
    (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) z (S.inverseAt w i j) =
      (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) z (S.inverseAt v k l) := by
  have recEq := S.inverse_rec3 w i j v k l eq launch hash sk
  have endpoints := S.inverse_tau w i j v k l eq 2 z.val (by decide) z.isLt
  simp only [Step.tag,top,recEq,endpoints]

#print axioms final_cell
#print axioms actual_input
#print axioms inverse_scan_word
#print axioms inverse_rec3
#print axioms inverse_top_tag
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
