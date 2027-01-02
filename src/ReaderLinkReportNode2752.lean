import ReaderLinkOtherTarget2752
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open _root_.Alias29.Contest (machinePrograms)

open RiscvZkvm.Rv64 ShrincsGolf.Riscv
set_option synthInstance.maxSize 35000
variable (w : {w // S.B.usable w}) (i j : Half)
open _root_.Uniform2752.Reader.PlaceLayers (treesL)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau top Step rec3 Opp scanInput)
open _root_.Uniform2752.Reader.PM
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)
open _root_.Uniform2752.Reuse.Mask.LogRows (suffix leaves)
open Short2755.Primary.RootGame.FitsCert (Tail)

open _root_.Uniform2752.Reader.PaidCylinder (paid_record_with_trace seenMap)
open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (stop rowIndex readTarget successPC)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (allowance)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel
  (Admitted onward traced)

open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (tau_shift_eq_reference)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot.PhysicalTerminal (taggedLeaf_of_builder)
open _root_.Uniform2752.Reuse.Mask.LogRows (top_covers outCarry)

open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Chain Search RingCut)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel
  (chain_admitted)


open _root_.Uniform2752.Reader.PaidCylinder (paid_record_with_result reportNode PaidTerminalNode
  stored_node_top stored_node_suffix)

open _root_.Alias29.U2752.Signer.Scan.Attached.Route (Picked)
theorem report_record {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller stopAt : MachineState}
    {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes} {L : Layer}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (chain : Chain x d u L before)
    (search : Search x d u L (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x L) before caller stopAt)
    (one : stopAt.getReg .x10 = 1) (p : Place)
    (same : addr (rowIndex L).val x.p = addr (rowIndex L).val p)
    (c : Fin (newCT (layerNumber L).succ.val)) (target : readTarget caller = c.val) :
    let t := tau (bank a Q) (layerNumber L).val (treeNumber x.p L) (S.inverseAt w i j)
    ∃ (r : PaidCell (domain a Q) p L → Option Ans) b, paidHit p L t c r b ∧
      S.coveredRecord w i j r ∧
      ∀ pairs, Picked x.p L pairs stopAt → ∀ f : Fin (leaves (layerNumber L).val),
        row x.p L = f.val → PaidTerminalNode p L t c r b f (reportNode L f.val pairs stopAt) := by
  intro t
  have tagged := S.inverse_builder w i j launch hash sk search.entry
  obtain ⟨_,hand⟩ := search.carry (search.tag.mpr one)
  obtain ⟨_,tree,_⟩ := hand.tree

  obtain ⟨qs,b,_,ok,⟨s,z,n,m,pre,tr,room⟩,_,actual,_⟩ :=
    paid_record_with_result (bank a Q) p L t c launch search.entry same target tagged tree.pc
  obtain ⟨k,path,_⟩ := search.path
  refine ⟨_,b,ok,?_,actual stopAt k path search.report one⟩
  intro q ans present
  unfold seenMap at present
  split_ifs at present with seen
  · have read := traced x.h (onward x.h (chain_admitted out past chain) pre room) tr seen
    rw [hash,sk] at read
    exact ⟨(congrFun hash q.val.val).symm.trans (Option.some.inj present), fun _ => ⟨x.m,read⟩⟩
  · cases present

theorem issued_report_node {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller stopAt : MachineState}
    {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes} {L : Layer}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (chain : Chain x d u L before)
    (search : Search x d u L (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x L) before caller stopAt)
    (one : stopAt.getReg .x10 = 1)
    {z : MachineState} (cut : RingCut x d u z) (upper : L ≠ .ht0)
    {pairs : _root_.Alias29.U2752.Signer.Scan.Lower.Pairs} (pick : Picked x.p L pairs stopAt) :
    (S.inverseRecords w i j).node (layerNumber L).val (treeNumber x.p L) (row x.p L) =
      some (reportNode L (row x.p L) pairs stopAt) := by
  obtain ⟨hi,lo⟩ := S.issued_covers w i j launch hash sk out past cut
  cases L with
  | ht0 => exact absurd rfl upper
  | ht2 =>
    obtain ⟨c,_,_,tag,_,_⟩ := hi
    have target := S.other_top_target w i j launch hash sk search.entry tag
    obtain ⟨r,b,ok,cov,actual⟩ := S.report_record w i j launch hash sk out past chain search one
      (0,0,0,x.p.2.2.2) rfl c target
    exact stored_node_top (bank a Q) input (S.inverseAt w i j) x.p.2.2.2 _ c r b tag
      (actual pairs pick x.p.2.2.1 rfl) (S.covered_match w i j w i j rfl ok cov)
  | ht1 =>
    obtain ⟨c,_,_,tag,_,_⟩ := lo
    have target := S.other_suffix_target w i j launch hash sk hi chain search.entry tag
    obtain ⟨r,b,ok,cov,actual⟩ := S.report_record w i j launch hash sk out past chain search one
      (0,0,x.p.2.2) rfl c target
    exact stored_node_suffix (bank a Q) input (S.inverseAt w i j) x.p.2.2 _ c r b tag
      (actual pairs pick x.p.2.1 rfl) (S.covered_match w i j w i j rfl ok cov)

#print axioms issued_report_node
#print axioms report_record
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
