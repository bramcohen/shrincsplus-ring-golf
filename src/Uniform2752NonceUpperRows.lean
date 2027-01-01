import Uniform2752NonceUpperOrigin
import Uniform2752NonceCacheLocal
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
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier rows Q sites × Half × Half → C)

variable (basis : UpperBasis C) (hb : Bank.book ⊆ D)

def UpperRows : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1),
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    UpperOrigin basis (base z) (rows t).menu (extend D ∅ (MemberTab.tab t))

variable (origin : UpperRows rows Q sites back base basis)

include hb origin in
theorem upperAt (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1) :
    UpperOrigin basis (base z) (cacheMenu rows Q sites back z u)
      (runTrial rows Q sites back inside z).h := by
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let h := extend D ∅ (MemberTab.tab t)
  let d := (compiled rows Q t).menu
  have atRow : Attached d (rows t).seed h (key z.2.1 z.2.2) (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  have old := origin z u
  have result := upperTransport basis (base z) hb atRow (lastKeeps B ω z.2.1 z.2.2)
    ⟨old.operand,old.release,old.packet⟩
  exact ⟨result.operand,result.release,result.packet⟩

include hb origin in
theorem upperLocal (y z : carrier rows Q sites × Half × Half)
    (uy : (installedDraw rows Q sites back).usable y.1)
    (uz : (installedDraw rows Q sites back).usable z.1)
    (p : P) (eq : base y = base z)
    (same : ∀ q ∈ D, Away p q → (runTrial rows Q sites back inside y).h q =
      (runTrial rows Q sites back inside z).h q) :
    UpperMatch (cacheMenu rows Q sites back y uy) (cacheMenu rows Q sites back z uz) := by
  have left := upperAt rows Q sites back inside base basis hb origin y uy
  have right := upperAt rows Q sites back inside base basis hb origin z uz
  rw [eq] at left
  exact upperPair basis (base z) hb left right same

#print axioms upperAt
#print axioms upperLocal
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
