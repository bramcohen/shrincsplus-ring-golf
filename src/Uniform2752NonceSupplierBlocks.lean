import Uniform2752NonceGateRanks
import Uniform2752NonceLocalZeros
import ReaderPhysicalAgreement2752
/-! See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


theorem actualZeros {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}
    (a : Attached d S h sk G) (keep : Keeps G D H) (hb : Bank.book ⊆ D) (p : P) :
    Count.physicalZeros sk H p = Physical.siteZeros G locator p := by
  have cover (c : DCell) : deepQuery c ∈ D := hb (Bank.included rfl)
  have eq : U (sampled sk H) H = G.Q.Z := by
    rw [a.quarter]
    refine (seed_congr _ S H ?_).trans (labels_eq S h H ?_).symm
    · exact fun l seed => readSeed a keep cover l seed
    · exact fun l ok ns => (readDeep a keep cover l ok ns).symm
  funext i
  let pair := locator (Uniform2754.Calls.Wire.widen (Physical.packed p)) (siteIndex p i)
  exact Prod.ext (congrFun eq pair.1) (congrFun eq pair.2)

#print axioms actualZeros
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
open Physical

variable (base : carrier rows Q sites × Half × Half → C)
    (ev : CacheEvidence rows Q sites back inside base)
    (pick : ∀ p, Count.PointerChoice p)

def PhysicalCache : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1),
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    let w := runTrial rows Q sites back inside z
    let b := Count.physicalBlocks w.sk D w.h pick
    ∃ req : Count.Block.Requests w.h b, ev.cache t = Count.Block.cache w.h b req

theorem machineOfCache (hb : Bank.book ⊆ D)
    (cache : PhysicalCache rows Q sites back inside base ev pick) :
    MachineBlocks rows Q sites back inside base ev := by
  intro z u
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let w := runTrial rows Q sites back inside z
  let G := B.gate ω z.2.1 z.2.2
  have attach : Attached (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t))
      (key z.2.1 z.2.2) G :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  obtain ⟨req,eq⟩ := cache z u
  refine ⟨Count.physicalBlocks w.sk D w.h pick,req,eq,
    fun p offer => Count.Block.success_of_offered (D := D) (pick p) offer,?_⟩
  intro p ok
  have same : Count.physicalZeros w.sk w.h p = siteZeros G locator p :=
    actualZeros attach (lastKeeps B ω z.2.1 z.2.2) hb p
  rw [← same]
  exact Count.livePhysical hb (pick p) ok

#print axioms machineOfCache
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
