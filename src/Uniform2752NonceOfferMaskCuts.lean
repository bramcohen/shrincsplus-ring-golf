import Uniform2752NonceOfferIssuedEvidence

/-! NonceOfferMaskCuts2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Uniform2752.SignRows (Stages)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

theorem FailedAt.evaluated {x : Paid} {row : Row} {t : MachineState}
    (bad : FailedAt x row t) (bank : TopBank x.old) :
    evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage row) := by
  obtain ⟨_,_,_,_,_,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  have clean := (launchVisit launch).1
  rw [compose,Stages.compose_eval,x.started.result clean]
  exact bad.2.2.2.2

#print axioms FailedAt.evaluated
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory
open ShrincsGolf OracleComp
open CappedWriter (Trial)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (pick)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def BoundedFailures (w : Trial Empty) (pair : Node × Node) (m : Message) (f : Failures) : Prop :=
  ∀ i < 2^25, ∀ p stage,
    pick (mark pair) (answer (tailEntry w.sk m) w.h i) = some p →
    evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h i)
      (answer (tailEntry w.sk m) w.h i) p) = Sum.inl stage →
    cutAt f p stage

theorem BoundedFailures.dispatch {w : Trial Empty} {pair : Node × Node} {m : Message}
    {f : Failures} (fail : BoundedFailures w pair m f) (y : Signature CappedWriter.size) :
    DispatchCuts w m pair y f := by
  intro T _ _ _ x sk hash msg roots _ bank n c _ _ _ _ row t bad _
  have hi : x.i < 2^25 := by have := x.scan.live.2; omega
  apply fail x.i hi x.p (failedStage row)
  · rw [← roots,← sk,← msg,← hash]
    exact (selectPhys_some x.selected).1
  · rw [← sk,← msg,← hash]
    exact bad.evaluated bank

#print axioms BoundedFailures.dispatch
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
open Short2755.Primary.RootGame.Alias29.Census (keep)
open BankHistory (BoundedFailures)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

def OfferFailureAtDraw : Prop :=
  let data := paidOrderedData d (offerInputs input f) hb Q
  let rs := directRows data hb
  let B := installedDraw rs Q sites back
  ∀ (z : carrier rs Q sites × Half × Half) (ok : B.usable z.1),
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let r := (rs t).signing
    let w := runTrial rs Q sites back inside z
    let s := issuedSource data hb Q t
    let mask := F (T.key t.val.1.1)
    r.accepted = BankHistory.acceptedAt mask ∧
    (∀ p, s.menu.active p → r.accepted p) ∧
    ∀ m y, s.Reached D w m y → BoundedFailures w r.pair m mask

theorem OfferFailureAtDraw.mask (h : OfferFailureAtDraw input d f hb Q sites back inside) :
    OfferMaskAtDraw input d f hb Q sites back inside := by
  unfold OfferMaskAtDraw
  intro data rs B z ok t r w s n _ _ _ _ m k es rel _ y reach
  obtain ⟨tag,sub,fail⟩ := h z ok
  have active : s.menu.active (w.place m y) := by
    rw [← reach.fit.2.1]
    exact reach.kept
  have accepted : r.accepted (w.place m y) := sub _ active
  change r.accepted = _ at tag
  rw [tag] at accepted
  unfold BankHistory.acceptedAt keep at accepted
  have free := (Finset.mem_filter.mp accepted).2
  exact ⟨tag,(fail m y reach).dispatch y,fun a => free (.inl a),
    fun a => free (.inr (.inl a)),fun a => free (.inr (.inr (.inl a))),
    fun a => free (.inr (.inr (.inr a)))⟩

#print axioms OfferFailureAtDraw.mask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
