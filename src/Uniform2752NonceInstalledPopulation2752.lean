import Uniform2752ReaderAgreeStep2752
import SignLogInstalledGridUsableRecord2752

/-! # Unified finite installed population carrying the reader charges (`5.1`, `5.1.2`, `5.1.4`)

Assembles the single finite installed population on `Ω := carrier (scanned Q rows rules) Q (sites a Q)`
using the clean `selector = none` + `MemberTab` stack:
* `SharedExterior` and `sharedExterior_spec` (`5.1.4`): shares `Δω`, `dω`, `tω`, `xω`, and `B.gate`
  across all columns `(i, j)` and charge suppliers via `Template.usable_record`.
* `InstalledPopulation51` and `installedPopulation_51` (`5.1`, `5.1.2`, `5.1.3`, `5.1.4`):
  simultaneously packages `PoolReadout`, `unusableMass`, `Template.usable_record`,
  `PoolBounds` (`scannedPopulation`), and `selector = none` active sign-step agreement
  (`agreeStep_of_issued`) on one common carrier and fallback `b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset OracleComp
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Channel (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp Run IsSign key)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Menu.Transport.QueueSite.Layout (Deep ReaderGateP)
open CappedWriter (size programs)
open _root_.Alias29.U2754.Images (RawTable request)
open _root_.Alias29.U2752 (SignerLog)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section

namespace SignedRow
open PopulationScope

section InstalledPop51
variable {J Z : Type} [Fintype Z] [DecidableEq J]
  {F : J → Failures} {T : Tags J Z}
  {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
  {keys : ProbComp J} (Q : ℕ)
  (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
  [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
  (rules : RawTable → Coins → BaseRules)

/-! ## 1. Shared exterior record across columns and charge suppliers (`5.1.4`) -/

/-- The shared exterior coordinates `(Δω, dω, tω, xω, gate)` extracted from one installed draw
`B := installedDraw (scanned Q rows rules) Q (sites a Q) b` (`5.1.4`). -/
structure SharedExterior
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q - 6) →
      Half → Half → Tables (domain a Q)) where
  B : Draw (carrier (scanned Q rows rules) Q (sites a Q)) Empty Supplier.Var (Q - 6) (domain a Q) :=
    installedDraw (scanned Q rows rules) Q (sites a Q) b
  Δω : {o // B.usable o} → Deep size Empty := B.layer
  dω : {o // B.usable o} → Tp (Q - 6) := B.suffix
  tω : {o // B.usable o} → Raw size Bool := B.tree
  xω : {o // B.usable o} → Empty × Coord → Label := B.labels
  gate : {o // B.usable o} → Half → Half → ReaderGateP size Empty Supplier.Var := B.gate

/-- Canonical shared exterior for `installedDraw (scanned Q rows rules) Q (sites a Q) b`. -/
def sharedExterior
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q - 6) →
      Half → Half → Tables (domain a Q)) : SharedExterior Q rows rules b := {}

/-- Every usable exterior `ω` of `sharedExterior Q rows rules b` satisfies `Template.usable_record`:
positive leaf mass, `usable (F k)`, `T.live k`, and identical `(Δω, fams, bg, tω, xω, dω)` across
all columns `(i, j)` (`5.1.4`). -/
theorem sharedExterior_spec
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q - 6) →
      Half → Half → Tables (domain a Q))
    (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
    (ω : {w // (installedDraw (scanned Q rows rules) Q (sites a Q) b).usable w}) :
    let P := plan (compiled (scanned Q rows rules) Q) (sites a Q)
    let E := sharedExterior Q rows rules b
    let t := (P.link (Q - 6)).symm ω
    let u := t.1
    let k := T.key u.val.1.1
    0 < T.p u.val.1.1 ∧ usable (F k) ∧ T.live k ∧
    E.Δω ω = P.layer u ∧ E.tω ω = P.tree u ∧
    E.xω ω = P.labels u ∧ E.dω ω = t.2.2.2 ∧
    (∀ i j, (E.gate ω i j).Δ = E.Δω ω ∧
      (E.gate ω i j).sk = key i j ∧
      (E.gate ω i j).fams = (P.gate u i j).fams ∧
      (E.gate ω i j).bg = (P.gate u i j).bg ∧
      E.gate ω i j = fullGate (P.gate u i j)
        (swapCells t.2.1 (P.decode i j u t.2.2.1).2).2) :=
  Template.usable_record (plan (compiled (scanned Q rows rules) Q) (sites a Q)) (Q - 6) b full ω

/-! ## 2. Unified installed population carrying the reader charges (`5.1`, `5.1.2`, `5.1.3`, `5.1.4`) -/

/-- One finite installed population on `Ω := carrier (scanned Q rows rules) Q (sites a Q)`
simultaneously supplying `PoolReadout`, `unusableMass` (`5.1.3`), `SharedExterior` (`5.1.4`),
`PoolBounds` (`5.1.2`), and `selector = none` active sign-step agreement (`Bridge 6`). -/
structure InstalledPopulation51 where
  back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q - 6) →
    Half → Half → Tables (domain a Q)
  readout : PoolReadout (installedDraw (scanned Q rows rules) Q (sites a Q) back)
    a (sites a Q) (Replicas (scanned Q rows rules) Q (sites a Q))
  ext : SharedExterior Q rows rules back
  unusable_eq :
    (Fintype.card {o // ¬ (installedDraw (scanned Q rows rules) Q (sites a Q) back).usable o} : ℚ) =
      lostMass F T * Fintype.card (carrier (scanned Q rows rules) Q (sites a Q))
  pool_bounds :
    PriorEvidence (scanned Q rows rules) Q (sites a Q) back (trials a Q) →
      PoolBounds (scanInput rows) rules (bank a Q) Q (sites a Q) back (trials a Q) readout
  agree_step :
    ∀ (ω : {o // (installedDraw (scanned Q rows rules) Q (sites a Q) back).usable o})
      (i j : Half)
      (hT : (installedDraw (scanned Q rows rules) Q (sites a Q) back).lastTable ω.1 i j =
        (installedDraw (scanned Q rows rules) Q (sites a Q) back).lastTable ω.1 i j)
      (n : ℕ),
      let B := installedDraw (scanned Q rows rules) Q (sites a Q) back
      let s := (schema (B.layer ω)).service (B.suffix ω)
      real programs (key i j) (B.gate ω i j).T s (B.tree ω) n =
        Run s (B.tree ω) (B.labels ω) n →
      IsSign s (B.tree ω) (B.labels ω) n →
      IssuedEvidence (scanned Q rows rules) Q (sites a Q) back ω i j
        (Run s (B.tree ω) (B.labels ω) n) →
      real programs (key i j) (B.gate ω i j).T s (B.tree ω) (n + 1) =
        Run s (B.tree ω) (B.labels ω) (n + 1)

/-- **5.1 / 5.1.2 / 5.1.3 / 5.1.4:** Constructs `InstalledPopulation51` on the single finite
carrier `carrier (scanned Q rows rules) Q (sites a Q)` from `rep`, `room`, and `traceOK`. -/
theorem installedPopulation_51 (rep : T.Represents keys)
    (room : Room (scanned Q rows rules) Q (sites a Q))
    (traceOK : TraceReady rows) :
    Nonempty (InstalledPopulation51 Q rows rules) := by
  obtain ⟨b, u, hbounds⟩ := scannedPopulation Q rows rules rep room traceOK
  refine ⟨⟨b, u, sharedExterior Q rows rules b,
    unusableMass (scanned Q rows rules) Q (sites a Q) b rep,
    hbounds,
    fun ω i j _ n hsame hsign hiss =>
      Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.agreeStep_of_issued
        (scanned Q rows rules) Q (sites a Q) b ω i j n hsame hsign hiss⟩⟩

end InstalledPop51

#print axioms sharedExterior_spec
#print axioms installedPopulation_51

end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
