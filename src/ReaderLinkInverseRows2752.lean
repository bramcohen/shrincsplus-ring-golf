import ReaderLinkInversePolicy2752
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


open _root_.Uniform2752.Reader.PaidCylinder (paidCylinders PaidTerminalNode stored_node_top stored_node_suffix)
open _root_.Uniform2752.Reuse.Mask.LogRows (suffix leaves)
open Short2755.Primary.RootGame.FitsCert (Tail)

def coveredRecord {p : Place} {L : Layer}
    (r : PaidCell (domain a Q) p L → Option Ans) :=
  ∀ u x, r u = some x → S.finalHash w i j u.val.val = x ∧
    (treeKind (classifyQuery u.val.val) → S.signerAt w i j u.val.val)

variable (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))

include eq in
theorem covered_match {p : Place} {L : Layer} {t : Tri (layerNumber L).val}
    {c : Fin (newCT (layerNumber L).succ.val)}
    {r : PaidCell (domain a Q) p L → Option Ans} {b : Opp (layerNumber L).val}
    (ok : paidHit p L t c r b) (cov : S.coveredRecord w i j r) :
    Cylinders.matchesBlock r (fun u => S.inverseAt v k l u.val) := by
  apply (S.inverse_matched v k l ok).mpr
  refine S.block_matched w i j v k l eq ok ?_ (fun u x h => (cov u x h).2)
  intro u x h
  have dir := AtomStep.occupied_direct ok h
  exact (S.word_at_cell w i j u.val).symm.trans ((S.direct_word w i j dir).symm.trans
    ((S.final_cell w i j u.val).symm.trans (cov u x h).1))

theorem suffix_prev (s : Tail) {t : Tri 2} {c : Fin (newCT 3)}
    {r : PaidCell (domain a Q) (0,0,0,s.2) .ht2 → Option Ans} {b : Opp 2}
    (tag : (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s.2 (S.inverseAt w i j) =
      some (s.2,t,c))
    (ok : paidHit (0,0,0,s.2) .ht2 t c r b)
    (mat : Cylinders.matchesBlock r (fun u => S.inverseAt w i j u.val)) :
    (suffix (bank a Q) (paidBase (bank a Q) input)).prev s (S.inverseAt w i j) = some b := by
  simp only [suffix,Step.next,tag,Option.bind_eq_bind,Option.bind_some]
  exact (paidCylinders (D := domain a Q) (0,0,0,s.2) .ht2 t c).select_of_success ok mat

include eq in
theorem inverse_suffix_tag {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u)
    (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) (s : Tail)
    {t : Tri 2} {c : Fin (newCT 3)}
    {r : PaidCell (domain a Q) (0,0,0,s.2) .ht2 → Option Ans} {b : Opp 2}
    (tag : (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s.2 (S.inverseAt w i j) =
      some (s.2,t,c))
    (ok : paidHit (0,0,0,s.2) .ht2 t c r b) (cov : S.coveredRecord w i j r) :
    (suffix (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s (S.inverseAt w i j) =
      (suffix (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s (S.inverseAt v k l) := by
  have other := (S.inverse_top_tag w i j v k l eq launch hash sk s.2).symm.trans tag
  have left := S.suffix_prev w i j s tag ok (S.covered_match w i j w i j rfl ok cov)
  have right := S.suffix_prev v k l s other ok (S.covered_match w i j v k l eq ok cov)
  have small : s.1.val + 512*s.2.val < 512*412 := by omega
  have endpoints := S.inverse_tau w i j v k l eq 1 (s.1.val + 512*s.2.val) (by decide) small
  unfold Step.tag
  rw [left,right]
  simp only [suffix,endpoints]

#print axioms covered_match
#print axioms suffix_prev
#print axioms inverse_suffix_tag
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
