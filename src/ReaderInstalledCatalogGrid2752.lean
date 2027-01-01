import ReaderInstalledLookupGrid2752
import ReaderInstalledCatalog2752

/-! See ReaderInstalledProducer2752 §43. -/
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

open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (labels : Member F T a D R → Loc → Lab)
    (get : Member F T a D R → Routed.Catalog) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]

def catalogLookup (t : Member F T a D R) : Routed.Lookup :=
  Routed.assemble (labels t) (Routed.supply (get t))

variable (inside : trialSites a Q ⊆ D)

def CatalogPrior : Prop :=
  ∀ (z : carrier (routeRows rows (catalogLookup labels get)) Q sites × Half × Half)
    (u : (installedDraw (routeRows rows (catalogLookup labels get)) Q sites back).usable z.1),
    let w := runTrial (routeRows rows (catalogLookup labels get)) Q sites back inside z
    let t := indexAt (routeRows rows (catalogLookup labels get)) Q sites back ⟨z.1,u⟩
    ∀ n < w.N, w.Agree n → w.Active n → IsSign w.p w.tree w.x n →
      ∀ m k es rel, Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
        (∀ p, w.kept p → OrderAt w m (rows t).signing.pair p) ∧
        Genuine w.h w.sk (labels t) ∧ Routed.Placed w m (get t)

variable (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt (routeRows rows (catalogLookup labels get)) Q sites back ω i j)
    (data : CatalogPrior rows labels get Q sites back inside)

include hb messages top data in
theorem ofCatalog : PriorEvidence (routeRows rows (catalogLookup labels get)) Q sites back inside := by
  let rs := routeRows rows (catalogLookup labels get)
  intro z u w r n lt ag act sign m k es rel node
  let ω : {o // (installedDraw rs Q sites back).usable o} := ⟨z.1,u⟩
  let t := indexAt rs Q sites back ω
  obtain ⟨orders,gen,placed⟩ := data z u n lt ag act sign m k es rel node
  have scan := top ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have ok : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some r.pair := scan
  have live := orderWitness w m r.pair orders
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h r.pair ok).returned
  have point : w.P = point2752 := rfl
  have ht : w.P.h = 197 := by rw [point] <;> rfl
  have tok : w.P.T = 75723 := by rw [point] <;> rfl
  have keep : w.kept = (rows t).menu.active :=
    trialKept a Q (installedDraw rs Q sites back) inside (drawKey (installedDraw rs Q sites back))
      (retained rs Q sites back) z u
  refine ⟨live,?_⟩
  change OutputRows w (Routed.table r.pair (rows t).menu.active (catalogLookup labels get t)) m
  rw [← keep]
  exact Routed.outputOfCatalog (x.install m ht tok ok boot live) ok gen placed

variable {C : Type} (base : carrier (routeRows rows (catalogLookup labels get)) Q sites × Half × Half → C)
    (dest : carrier (routeRows rows (catalogLookup labels get)) Q sites × Half × Half → Tab D)
    (secret : C → SecretKey) (rebuild : C → P → Hash → Menu V)

include messages top data in
def catalogGrid
    (atDest : ∀ y, dest y = lastTableAt (installedDraw (routeRows rows (catalogLookup labels get)) Q sites back) y)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (coins : ∀ y z, base y = base z →
      (installedDraw (routeRows rows (catalogLookup labels get)) Q sites back).coins y.1 =
      (installedDraw (routeRows rows (catalogLookup labels get)) Q sites back).coins z.1)
    (menus : MenuRows (routeRows rows (catalogLookup labels get)) Q sites back inside base rebuild) :
    RunGrid (installedDraw (routeRows rows (catalogLookup labels get)) Q sites back) base dest hb (compute secret)
      (runTrial (routeRows rows (catalogLookup labels get)) Q sites back inside) :=
  runGrid (routeRows rows (catalogLookup labels get)) Q sites back inside hb messages top base dest secret
    atDest keyAt coins (menuRecipe secret rebuild)
    (recorded (routeRows rows (catalogLookup labels get)) Q sites back inside base secret rebuild keyAt hb messages menus)
    (ofCatalog rows labels get Q sites back inside hb messages top data)

#print axioms ofCatalog
#print axioms catalogGrid
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
