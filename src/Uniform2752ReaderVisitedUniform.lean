import Uniform2752ReaderRecordedUniform
import ReaderCarryOwner2752
import R3uVisits2752

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reuse.Mask.LogRows

open _root_.Uniform2752.GiveUp.LogRows.Orders.OwnerModel (orderCalls orderOwner J)

theorem domainForRows (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) :
    ∃ D : Finset ShrincsGolf.Query, logDomain a ⊆ D ∧ extra ⊆ D ∧
      ∀ q : ShrincsGolf.Query, q.1 = 0 → q ∈ D := by
  let W := (Finset.univ : Finset (ShrincsGolf.Bytes 64)).image
    (fun y => (⟨0,y⟩ : ShrincsGolf.Query))
  refine ⟨(logDomain a ∪ extra) ∪ W, ?_, ?_, ?_⟩
  · intro q h
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  · intro q h
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
  · rintro ⟨n,y⟩ hn
    change n = 0 at hn
    subst n
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩))

theorem visitedUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (one : ∀ q : ShrincsGolf.Query, q.1 = 0 → q ∈ D)
    (base : LogRows.Calls D) (visits : PaidVisits base)
    (σ : ∀ p, Fin (Uniform2752.CountScreen.newCT 0) → Equiv.Perm (J D p))
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    let C := orderCalls base σ input
    let hb := (log_book_sub a).trans domain
    ∀
      {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
      (rep : T.Represents (avgKeys nu (Experiment.original D)))
      (hu : ∀ k, T.live k → usable (LogRows.failure hb C k))
      (full : ∀ k, usable (LogRows.failure hb C k) → 0 < T.mass k → T.live k)
      (panels : T.B → PhysicalTag SignerLog.sub.sizes I)
      {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
      {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b : T.B),
      GridBounds (LogRows.failure hb C) T Q (slots T a Q panels b) hu Usable X fee η →
      logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) →
      ∃ r : LogReader a Q, UniformRows r := by
  intro C hb
  have runs : RecordedZeros C :=
    ⟨visits.records.top, visits.records.suffix, visits.records.branch⟩
  exact physicalUniform a Q low hi D domain C
    (recordedTop C hb runs) (recordedSuffix C hb runs) (recordedBranch C hb runs)
    (orderOwner hb base σ input one)
    (decisionRows D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))

#print axioms domainForRows
#print axioms visitedUniform
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
