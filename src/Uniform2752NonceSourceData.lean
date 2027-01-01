import Uniform2752NonceColumnMenu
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

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (source : Member F T a D R → MenuSource) (hb : Bank.book ⊆ D) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier (sourceRows source hb) Q sites × Half × Half → C)

    (raw : C → RawTable) (release : C → History size → Query → Bool)

structure SourceData where
  profile : C → P → Fin 3
  cap : C → ℕ → ℕ
  fields : ∀ (z : carrier (sourceRows source hb) Q sites × Half × Half)
    (u : (installedDraw (sourceRows source hb) Q sites back).usable z.1),
    let t := indexAt (sourceRows source hb) Q sites back ⟨z.1,u⟩
    (source t).raw = raw (base z) ∧ (source t).release = release (base z) ∧
      (source t).profile = profile (base z) ∧ (source t).cap = cap (base z)
  agree : ∀ (y z : carrier (sourceRows source hb) Q sites × Half × Half)
    (uy : (installedDraw (sourceRows source hb) Q sites back).usable y.1)
    (uz : (installedDraw (sourceRows source hb) Q sites back).usable z.1)
    (p : P), base y = base z →
    (∀ q ∈ D, Away p q → (runTrial (sourceRows source hb) Q sites back inside y).h q =
      (runTrial (sourceRows source hb) Q sites back inside z).h q) →
    let s := indexAt (sourceRows source hb) Q sites back ⟨y.1,uy⟩
    let t := indexAt (sourceRows source hb) Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (source s).cache.active r → Supplier.Agrees r (source s).cache (source t).cache (source s).hide (source t).hide

def sourceEvidence (data : SourceData source hb Q sites back inside base raw release) :
    CacheEvidence (sourceRows source hb) Q sites back inside base where
  cache t := (source t).cache
  hide t := (source t).hide
  profile := data.profile
  cap := data.cap
  agree := data.agree
  supplied := by
    intro z u
    let t := indexAt (sourceRows source hb) Q sites back ⟨z.1,u⟩
    have eq := (source t).supplied hb (MemberTab.tab t)
    have prof : (source t).profile = data.profile (base z) := (data.fields z u).2.2.1
    have lim : (source t).cap = data.cap (base z) := (data.fields z u).2.2.2
    rw [prof,lim] at eq
    exact eq

theorem sourceBefore (data : SourceData source hb Q sites back inside base raw release) :
    BeforeColumns (sourceRows source hb) Q sites back base hb raw release :=
  beforeSource source hb Q sites back base raw release
    (fun z u => ⟨(data.fields z u).1,(data.fields z u).2.1⟩)

#print axioms sourceEvidence
#print axioms sourceBefore
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
