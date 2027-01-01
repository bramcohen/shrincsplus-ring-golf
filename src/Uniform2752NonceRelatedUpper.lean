import Uniform2752NonceFirstBackground

/-! NonceAwayEligibility2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Signer.Scan.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (request_low)
open Short2755.Primary.RootGame.FitsCert (P)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FirstTrial firstHash_off firstHash)

open Uniform2752.Reader.PlaceLayers (allTrees)
open Uniform2752.Reader.Program (queryList)
open TopReplay (mixed Scheduled)
attribute [local irreducible] allTrees

variable {raw : RawTable} {p : P} {h g H G : Hash}

def RelatedUpper (raw : RawTable) (p : P) (h g : Hash) : Prop :=
  (∀ q ∈ queryList (mixed raw h) (allTrees 0), mixed raw h q = mixed raw g q) ∧
  ∀ q, DirectGate.Direct q → Away p q → h q = g q

theorem mixedOnList (sched : Scheduled raw h H) :
    ∀ q ∈ queryList (mixed raw h) (allTrees 0), mixed raw h q = mixed raw H q := by
  intro q mem
  unfold mixed UpperWalk.mix
  cases ck : cls q with
  | none => rfl
  | some k => exact (sched q mem k ck).symm

theorem relatedOfScheduled (hb : Bank.book ⊆ D)
    (left : Scheduled raw h H) (right : Scheduled raw g G)
    (ld : ∀ q, DirectGate.Direct q → H q = h q)
    (rd : ∀ q, DirectGate.Direct q → G q = g q)
    (same : ∀ q ∈ D, Away p q → H q = G q) : RelatedUpper raw p h g := by
  constructor
  · have e : mixed raw H = mixed raw G := UpperWalk.mixEq hb _ p _ _ same
    have l := UpperWalk.onList _ _ (allTrees 0) (mixedOnList left)
    have r := UpperWalk.onList _ _ (allTrees 0) (mixedOnList right)
    rw [e] at l
    intro q mem
    have mem' := mem
    rw [l,← r] at mem'
    exact (mixedOnList left q mem).trans ((congrFun e q).trans (mixedOnList right q mem').symm)
  · intro q dir away
    exact (ld q dir).symm.trans ((same q (hb (Bank.included dir.1)) away).trans (rd q dir))

theorem RelatedUpper.scheduled (rel : RelatedUpper raw p h g) (old : Scheduled raw h H) :
    Scheduled raw g H := by
  intro q mem k ck
  rw [← UpperWalk.onList _ _ (allTrees 0) rel.1] at mem
  have eq := rel.1 q mem
  unfold mixed UpperWalk.mix at eq
  rw [ck] at eq
  exact (old q mem k ck).trans eq

theorem RelatedUpper.leaves (rel : RelatedUpper raw p h g) :
    evalWithAnswerFn (mixed raw h) (layerLeaves 0 3 0) =
      evalWithAnswerFn (mixed raw g) (layerLeaves 0 3 0) :=
  TopReplay.evalList _ _ _ fun q mem => rel.1 q (TopReplay.firstTree _ q mem)

#print axioms mixedOnList
#print axioms relatedOfScheduled
#print axioms RelatedUpper.scheduled
#print axioms RelatedUpper.leaves
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
