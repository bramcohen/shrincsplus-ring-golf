import ReaderInstalledLookup2752
import ReaderInstalledRecover2752
import Uniform2752NonceRecorded

/-! Fix the routing rule before expanding the draw. ReaderInstalledProducer2752 §17. -/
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

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (get : Member F T a D R → Routed.Lookup) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]

def routeRows (u : Member F T a D R) : SignedRow V :=
  let r := rows u
  {r with signing := {r.signing with
    rows := Routed.table r.signing.pair r.menu.active (get u)}}

variable (inside : trialSites a Q ⊆ D)

def LookupPrior : Prop :=
  ∀ (z : carrier (routeRows rows get) Q sites × Half × Half)
    (u : (installedDraw (routeRows rows get) Q sites back).usable z.1),
    let w := runTrial (routeRows rows get) Q sites back inside z
    let t := indexAt (routeRows rows get) Q sites back ⟨z.1,u⟩
    ∀ n < w.N, w.Agree n → w.Active n → IsSign w.p w.tree w.x n →
      ∀ m k es rel, Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
        (∀ p, w.kept p → OrderAt w m (rows t).signing.pair p) ∧ Routed.Projected w m (get t)

variable (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt (routeRows rows get) Q sites back ω i j)
    (data : LookupPrior rows get Q sites back inside)

include hb messages top data in
theorem ofLookup : PriorEvidence (routeRows rows get) Q sites back inside := by
  let rs := routeRows rows get
  apply ofPhysical rs Q sites back inside hb messages top
  intro z u w r n lt ag act sign m k es rel node
  let t := indexAt rs Q sites back ⟨z.1,u⟩
  obtain ⟨orders,projection⟩ := data z u n lt ag act sign m k es rel node
  have scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some (rows t).signing.pair :=
    top ⟨z.1,u⟩ z.2.1 z.2.2
  have keep : w.kept = (rows t).menu.active :=
    trialKept a Q (installedDraw rs Q sites back) inside (drawKey (installedDraw rs Q sites back))
      (retained rs Q sites back) z u
  refine ⟨orders,?_⟩
  change NumericRows w (Routed.table (rows t).signing.pair (rows t).menu.active (get t)) m
  rw [← keep]
  exact Routed.numeric w m (get t) scan projection

variable {C : Type} (base : carrier (routeRows rows get) Q sites × Half × Half → C)
    (dest : carrier (routeRows rows get) Q sites × Half × Half → Tab D)
    (secret : C → SecretKey) (rebuild : C → P → Hash → Menu V)

include messages top data in
def lookupGrid
    (atDest : ∀ y, dest y = lastTableAt (installedDraw (routeRows rows get) Q sites back) y)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (coins : ∀ y z, base y = base z →
      (installedDraw (routeRows rows get) Q sites back).coins y.1 =
      (installedDraw (routeRows rows get) Q sites back).coins z.1)
    (menus : MenuRows (routeRows rows get) Q sites back inside base rebuild) :
    RunGrid (installedDraw (routeRows rows get) Q sites back) base dest hb (compute secret)
      (runTrial (routeRows rows get) Q sites back inside) :=
  runGrid (routeRows rows get) Q sites back inside hb messages top base dest secret
    atDest keyAt coins (menuRecipe secret rebuild)
    (recorded (routeRows rows get) Q sites back inside base secret rebuild keyAt hb messages menus)
    (ofLookup rows get Q sites back inside hb messages top data)

#print axioms ofLookup
#print axioms lookupGrid
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
