import Uniform2752ReaderFixedLog
import Uniform2752ReaderLogAssembly
import ReaderMeasureMask2752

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

theorem changeDefault {K Z I : Type} [Fintype Z] [DecidableEq K]
    {F : K → Failures} {T : Tags K Z}
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {panels : T.B → PhysicalTag SignerLog.sub.sizes I}
    {hu : ∀ k, T.live k → usable (F k)}
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Us : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b c : T.B)
    (h : GridBounds F T Q (slots T a Q panels b) hu Us X fee η) :
    GridBounds F T Q (slots T a Q panels c) hu Us X fee η :=
  ⟨h.count, h.source, h.path⟩

theorem physicalUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (C : LogRows.Calls D) :
    let hb := (log_book_sub a).trans domain
    ∀ (ft : ∀ t x, UpperFacts (Ut₀ hb C) t x 3)
      (fs : ∀ s x, UpperFacts (Us₀ hb C) s x 2)
      (fb : ∀ b x, UpperFacts (Ub₀ hb C) b x 1)
      (fo : ∀ p x, OwnerFacts (Uo₀ hb C) p x)
      (rows : RowsPremise D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
        (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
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
  intro hb ft fs fb fo rows Z instZ T rep hu full panels Ω instΩ ne Usable X fee η b grid transfer
  let r := physicalReader a Q D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
    (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) low hi domain
    (fun _ _ => ft) (fun _ _ => fs) (fun _ _ => fb) (fun _ _ => fo)
    rows T rep hu full panels (fun c => changeDefault b c grid) transfer
  exact ⟨r, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

#print axioms changeDefault
#print axioms physicalUniform
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
