import Uniform2752NonceCatalogMatch
import Uniform2752NonceTopPopulation
import Uniform2752ReaderPartialAssembly2752

/-! Final bridge (`1.1.1.13.4.8.1,3.3,4–6`):
1. `grid_agreeStep_of_issued`: lifts `SignedRow.advance` (`selector = none`, `Match.issue_advance`)
   through `SignedRow.grid` (`OnDraw`) and `scopeWalk` to the exact `BoundsOpenHypotheses.agreeStep`
   type (`real (machinePrograms images2752) (key a' s') (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
   (gridServiceP GD.Δ dω ω) (tω ω) (i + 1) = Run ... (i + 1)` for `i < Q - 6`) for any `GridData`
   aligned with `B := installedDraw rows Q sites back`.
2. `scannedPopulation_of_issued`: uses the rewired `SignedRow.scannedPopulation` (via
   `SignedRow.advance` → `Match.issue_advance`, with `PriorEvidence` / `PriorNode` retired) to
   deliver `PoolBounds` from `IssuedEvidence` on the same `selector = none` draw.

`IssuedEvidence` remains a named hypothesis (discharged by `4.5`).
See ReturnAgreement2752.md §§3.1, 4.1–4.2. -/
namespace Uniform2752.Reader.AgreeStep
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Menu (Label)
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

/-! ### 1. Exact `BoundsOpenHypotheses.agreeStep` lift via `OnDraw` + `scopeWalk` (D1) -/

/-- Exact `BoundsOpenHypotheses.agreeStep` step-agreement equation on `Ω := carrier rows Q sites`
with `B := installedDraw rows Q sites back`, lifted from `SignedRow.advance` (`selector = none`)
via `SignedRow.grid` (`OnDraw`) and `scopeWalk` (`TrialScope` transport). -/
theorem grid_agreeStep_of_issued
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (data : IssuedEvidence rows Q sites back inside)
    (GD : GridData images2752.sizes Empty V
      {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω})
    (Tf : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω} →
      Fin (2 ^ 128) → Fin (2 ^ 128) → Query → BitVec 256)
    (dω : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω} → Tp (Q - 6))
    (tω : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω} →
      Channel.Raw images2752.sizes Bool)
    (xω : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω} →
      Empty × Coord → Label)
    (Keep : carrier rows Q sites → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop)
    (Active : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω} →
      Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop)
    (hΔ : GD.Δ = (installedDraw rows Q sites back).layer)
    (hd : dω = (installedDraw rows Q sites back).suffix)
    (ht : tω = (installedDraw rows Q sites back).tree)
    (hx : xω = (installedDraw rows Q sites back).labels)
    (hgate : GD.gate Tf = (installedDraw rows Q sites back).gate)
    (hAct : ∀ ω a' s' i, Active ω a' s' i →
      (runTrial rows Q sites back inside (ω.1, a', s')).Active i) :
    ∀ (ω : {ω : carrier rows Q sites // (installedDraw rows Q sites back).usable ω}) a' s',
      Keep ω.1 a' s' →
      ¬ IGen (key a' s') (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s' j) →
      ∀ i < Q - 6,
        real (machinePrograms images2752) (key a' s')
            (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
            (gridServiceP GD.Δ dω ω) (tω ω) i =
          Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i → Active ω a' s' i →
        real (machinePrograms images2752) (key a' s')
            (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
            (gridServiceP GD.Δ dω ω) (tω ω) (i + 1) =
          Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (i + 1) := by
  intro ω a' s' _ _ _ i hi hstep hsign hact
  let B := installedDraw rows Q sites back
  let w := runTrial rows Q sites back inside (ω.1, a', s')
  have onGrid : OnDraw w B ω a' s' :=
    SignedRow.grid rows Q sites back ω a' s' inside hb top
  have hagree : ∀ q ∈ D,
      gridDestP B.layer B.suffix B.tree B.labels B.gate ω a' s' q = w.h q := by
    intro q mem
    rw [onGrid.hash, Draw.lastTable, dif_pos ω.property]
    simp only [extend, dif_pos mem]
    rfl
  rw [hΔ, hd, ht, hx, hgate] at hstep hsign ⊢
  have hprog : machinePrograms images2752 = programs := rfl
  rw [hprog] at hstep ⊢
  have hwalk_i := (scopeWalk w hagree onGrid.domain i).1
  have hwalk_next := (scopeWalk w hagree onGrid.domain (i + 1)).1
  have wag : w.Agree i := by
    change real programs w.sk w.h w.p w.tree i = Run w.p w.tree w.x i
    rw [← hwalk_i, onGrid.seed, onGrid.service, onGrid.tree, onGrid.labels]
    exact hstep
  have wsign : IsSign w.p w.tree w.x i := by
    rw [onGrid.service, onGrid.tree, onGrid.labels]
    exact hsign
  have wi : i < w.N := by rw [onGrid.size]; exact hi
  have wnext : w.Agree (i + 1) :=
    SignedRow.advance rows Q sites back inside hb messages top data
      (ω.1, a', s') ω.property i wi wag (hAct ω a' s' i hact) wsign
  change real programs w.sk w.h w.p w.tree (i + 1) = Run w.p w.tree w.x (i + 1) at wnext
  rw [← hwalk_next, onGrid.seed, onGrid.service, onGrid.tree, onGrid.labels] at wnext
  exact wnext

/-! ### 2. Rewired `scannedPopulation` on `IssuedEvidence` (`selector = none`, D3) -/

/-- On `scanned Q rows rules` (`selector = none`), `SignedRow.scannedPopulation` directly takes
`IssuedEvidence` (via `SignedRow.advance` → `Match.issue_advance`, with `PriorEvidence` retired)
and yields `PoolBounds` (hence `hI_pop` and `hKb`) on the same draw. -/
theorem scannedPopulation_of_issued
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
      IssuedEvidence (scanned Q rows rules) Q (PopulationScope.sites a Q) b
          (PopulationScope.trials a Q) →
        PoolBounds (scanInput rows) rules (PopulationScope.bank a Q) Q
          (PopulationScope.sites a Q) b (PopulationScope.trials a Q) u :=
  scannedPopulation Q rows rules rep room traceOK

/-- Explicit-fallback variant (`opus-b1` D5): given any fixed `b` (e.g. `S.back`) and
`u : PoolReadout (installedDraw (scanned Q rows rules) Q (sites a Q) b) ...` on that exact `b`,
`IssuedEvidence` on that same `b` directly yields `PoolBounds` on `b` and `u`. -/
theorem scannedPopulation_at_back
    {R : Type} [Fintype R] [Nonempty R] {keys : ProbComp J}
    (rows : Member F T a (PopulationScope.domain a Q) R → SignedRow Supplier.Var)
    [MemberTab (Member F T a (PopulationScope.domain a Q) R) (PopulationScope.domain a Q)]
    (rules : RawTable → Coins → BaseRules)
    (rep : T.Represents keys)
    (traceOK : TraceReady rows)
    (b : LocalPool (Rows T a (PopulationScope.domain a Q) R)
          (PopulationScope.domain a Q) (Q - 6) → Half → Half →
          Tables (PopulationScope.domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout
        (installedDraw (scanned Q rows rules) Q (PopulationScope.sites a Q) b)
        a (PopulationScope.sites a Q) E)
    (data : IssuedEvidence (scanned Q rows rules) Q (PopulationScope.sites a Q) b
        (PopulationScope.trials a Q)) :
    PoolBounds (scanInput rows) rules (PopulationScope.bank a Q) Q
      (PopulationScope.sites a Q) b (PopulationScope.trials a Q) u :=
  poolPopulation (scanInput rows) rules (PopulationScope.bank a Q) Q
    (PopulationScope.sites a Q) b (PopulationScope.trials a Q) u rep
    (PopulationScope.messages a Q)
    (scanOfMembers rows rules (PopulationScope.bank a Q) Q (PopulationScope.sites a Q) b)
    traceOK data

#print axioms grid_agreeStep_of_issued
#print axioms scannedPopulation_of_issued
#print axioms scannedPopulation_at_back
end
end Uniform2752.Reader.AgreeStep
