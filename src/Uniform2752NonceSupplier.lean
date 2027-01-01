import Uniform2752NonceUpperRows
import Uniform2752NonceCacheGrid
import ReaderPhysicalLocal2752
/-! See NonceRun2752.md. -/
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
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier rows Q sites × Half × Half → C)

structure CacheEvidence where
  cache : Member F T a D R → Supplier.Cache
  hide : Member F T a D R → Supplier.Hide
  profile : C → P → Fin 3
  cap : C → ℕ → ℕ
  supplied : ∀ (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1),
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    Supplier.Supplied (cache t) (profile (base z)) (cap (base z)) (hide t)
      (cacheMenu rows Q sites back z u)
  agree : ∀ (y z : carrier rows Q sites × Half × Half)
    (uy : (installedDraw rows Q sites back).usable y.1)
    (uz : (installedDraw rows Q sites back).usable z.1)
    (p : P), base y = base z →
    (∀ q ∈ D, Away p q → (runTrial rows Q sites back inside y).h q =
      (runTrial rows Q sites back inside z).h q) →
    let s := indexAt rows Q sites back ⟨y.1,uy⟩
    let t := indexAt rows Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (cache s).active r → Supplier.Agrees r (cache s) (cache t) (hide s) (hide t)

variable (basis : UpperBasis C) (hb : Bank.book ⊆ D)
    (origin : UpperRows rows Q sites back base basis)
    (ev : CacheEvidence rows Q sites back inside base)

include hb origin ev in
theorem cacheOfSupplier : CacheLocal rows Q sites back inside base := by
  intro y z uy uz p eq same
  have left := ev.supplied y uy
  have right := ev.supplied z uz
  dsimp only at left right
  rw [eq] at left
  have forward := ev.agree y z uy uz p eq same
  have backward := ev.agree z y uz uy p eq.symm (fun q mem away => (same q mem away).symm)
  refine ⟨rfl,left.profile.trans right.profile.symm,left.cap.trans right.cap.symm,?_,?_,
    upperLocal rows Q sites back inside base basis hb origin y z uy uz p eq same⟩
  · intro r ne
    rw [left.active,right.active]
    exact ⟨fun yes => (forward r ne yes).active.mp yes,
      fun yes => (backward r ne yes).active.mp yes⟩
  · intro r ne yes s pos
    rw [left.active] at yes
    exact (forward r ne yes).picked pos left right

include hb origin ev in
theorem menusOfSupplier (w : carrier rows Q sites × Half × Half)
    (uw : (installedDraw rows Q sites back).usable w.1) :
    ∃ rebuild, MenuRows rows Q sites back inside base rebuild :=
  menuOfCache rows Q sites back inside base
    (cacheOfSupplier rows Q sites back inside base basis hb origin ev) w uw

#print axioms cacheOfSupplier
#print axioms menusOfSupplier
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
