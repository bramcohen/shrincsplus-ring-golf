import Uniform2752NonceCatalogMatch
import Uniform2752NonceTopPopulation
import Uniform2752ReaderPartialAssembly2752

/-! Final bridge (`1.1.1.13.4.8.1,3.3,4–6`): simultaneously discharges
1. `BoundsOpenHypotheses.agreeStep` (`Uniform2752ReaderPartialAssembly2752.lean`), and
2. `scannedPopulation` `PriorEvidence` / `IssuedEvidence` (`Uniform2752NonceTopPopulation.lean`)
on the single `selector = none` routed `installedDraw`.
See ReturnAgreement2752.md §§3.1, 4.1–4.2. -/
namespace Uniform2752.Reader.AgreeStep
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins msg)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Contest (extend machinePrograms)
open _root_.Alias29.U2754.Images (Bank RawTable request)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2752.LogCap (saltWire)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

/-! ### 1. Discharging `BoundsOpenHypotheses.agreeStep` on `installedDraw` (`selector = none`) -/

/-- One-step walk agreement on the `selector = none` `installedDraw`, directly in the
shape required by `BoundsOpenHypotheses.agreeStep` (`Uniform2752ReaderPartialAssembly2752`). -/
theorem agreeStep_of_issued
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (data : IssuedEvidence rows Q sites back inside)
    (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half)
    {u : ℕ} (hu : u < (runTrial rows Q sites back inside (ω.val, i, j)).N)
    (ag : (runTrial rows Q sites back inside (ω.val, i, j)).Agree u)
    (act : (runTrial rows Q sites back inside (ω.val, i, j)).Active u)
    (sign : IsSign
      (runTrial rows Q sites back inside (ω.val, i, j)).p
      (runTrial rows Q sites back inside (ω.val, i, j)).tree
      (runTrial rows Q sites back inside (ω.val, i, j)).x u) :
    (runTrial rows Q sites back inside (ω.val, i, j)).Agree (u + 1) :=
  advance_of_issued rows Q sites back inside hb messages top data (ω.val, i, j) ω.property
    u hu ag act sign

/-- Lift `IssuedEvidence` on `installedDraw` directly to the grid-level `real = Run` step
equation (`BoundsOpenHypotheses.agreeStep`) via `OnDraw` (`SignedRow.grid`). -/
theorem grid_agreeStep_of_issued
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (data : IssuedEvidence rows Q sites back inside)
    (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half)
    {u : ℕ} (hu : u < (runTrial rows Q sites back inside (ω.val, i, j)).N)
    (hstep :
      real programs
        (runTrial rows Q sites back inside (ω.val, i, j)).sk
        (runTrial rows Q sites back inside (ω.val, i, j)).h
        (runTrial rows Q sites back inside (ω.val, i, j)).p
        (runTrial rows Q sites back inside (ω.val, i, j)).tree u =
      Run
        (runTrial rows Q sites back inside (ω.val, i, j)).p
        (runTrial rows Q sites back inside (ω.val, i, j)).tree
        (runTrial rows Q sites back inside (ω.val, i, j)).x u)
    (act : (runTrial rows Q sites back inside (ω.val, i, j)).Active u)
    (sign : IsSign
      (runTrial rows Q sites back inside (ω.val, i, j)).p
      (runTrial rows Q sites back inside (ω.val, i, j)).tree
      (runTrial rows Q sites back inside (ω.val, i, j)).x u) :
    real programs
      (runTrial rows Q sites back inside (ω.val, i, j)).sk
      (runTrial rows Q sites back inside (ω.val, i, j)).h
      (runTrial rows Q sites back inside (ω.val, i, j)).p
      (runTrial rows Q sites back inside (ω.val, i, j)).tree (u + 1) =
    Run
      (runTrial rows Q sites back inside (ω.val, i, j)).p
      (runTrial rows Q sites back inside (ω.val, i, j)).tree
      (runTrial rows Q sites back inside (ω.val, i, j)).x (u + 1) :=
  agreeStep_of_issued rows Q sites back inside hb messages top data ω i j hu hstep act sign

/-! ### 2. Discharging `scannedPopulation` `PriorEvidence` on the same `selector = none` draw -/

/-- Whenever `IssuedEvidence` holds on `scanned Q rows rules` and is packaged into
`PriorEvidence` (or via `advance_of_issued` in `runGrid`), `scannedPopulation` yields
`PoolBounds` (hence `hI_pop` and `hKb`) on the exact same `selector = none` draw. -/
theorem scannedPopulation_bridge
    {R : Type} [Fintype R] [Nonempty R] {keys : ProbComp J}
    (rows : Member F T a (PopulationScope.domain a Q) R → SignedRow Supplier.Var)
    [MemberTab (Member F T a (PopulationScope.domain a Q) R) (PopulationScope.domain a Q)]
    (rules : RawTable → Coins → BaseRules)
    (rep : T.Represents keys)
    (room : Room (scanned Q rows rules) Q (PopulationScope.sites a Q))
    (traceOK : TraceReady rows) :
    ∃ (b : LocalPool (Rows T a (PopulationScope.domain a Q) R)
          (PopulationScope.domain a Q) (Q - 6) → Half → Half →
          Tables (PopulationScope.domain a Q))
      (u : PoolReadout
        (installedDraw (scanned Q rows rules) Q (PopulationScope.sites a Q) b)
        a (PopulationScope.sites a Q)
        (Replicas (scanned Q rows rules) Q (PopulationScope.sites a Q))),
      (PriorEvidence (scanned Q rows rules) Q (PopulationScope.sites a Q) b
          (PopulationScope.trials a Q) →
        PoolBounds (scanInput rows) rules (PopulationScope.bank a Q) Q
          (PopulationScope.sites a Q) b (PopulationScope.trials a Q) u) ∧
      (IssuedEvidence (scanned Q rows rules) Q (PopulationScope.sites a Q) b
          (PopulationScope.trials a Q) →
        ∀ (ω : {o // (installedDraw (scanned Q rows rules) Q (PopulationScope.sites a Q) b).usable o})
          (i j : Half),
          let w := runTrial (scanned Q rows rules) Q (PopulationScope.sites a Q) b
            (PopulationScope.trials a Q) (ω.val, i, j)
          ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t → w.Agree (t + 1)) := by
  obtain ⟨b, u, hpop⟩ := scannedPopulation Q rows rules rep room traceOK
  refine ⟨b, u, hpop, fun hissued ω i j t lt ag act sign => ?_⟩
  exact agreeStep_of_issued (scanned Q rows rules) Q (PopulationScope.sites a Q) b
    (PopulationScope.trials a Q) (PopulationScope.bank a Q)
    (PopulationScope.messages a Q)
    (scanOfMembers rows rules (PopulationScope.bank a Q) Q (PopulationScope.sites a Q) b)
    hissued ω i j lt ag act sign

#print axioms agreeStep_of_issued
#print axioms grid_agreeStep_of_issued
#print axioms scannedPopulation_bridge
end
end Uniform2752.Reader.AgreeStep
