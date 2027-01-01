import Uniform2752NonceLiveReplay

/-! Discharge the label and chosen fields of SourceData by replay. See NonceCount2752.md. -/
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
    (input : Member F T a D R → MenuSource)
variable [MemberTab (Member F T a D R) D]
    (reads : ∀ t, VectorReads (initialVector input t))

def readSource := vectorSource input (fun t => (reads t).requests)

open Physical (Slot packed)
open Uniform2754.Calls.Wire (widen)
variable (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half → C)

    (raw : C → RawTable) (release : C → History size → Query → Bool)

structure LiveData where
  visits : LiveVisits (sourceRows (readSource input reads) hb) Q
  profile : C → P → Fin 3
  cap : C → ℕ → ℕ
  fields : ∀ (z : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half)
    (u : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable z.1),
    let t := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨z.1,u⟩
    (readSource input reads t).raw = raw (base z) ∧ (readSource input reads t).release = release (base z) ∧
      (readSource input reads t).profile = profile (base z) ∧ (readSource input reads t).cap = cap (base z)
  control : ∀ (y z : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half)
    (uy : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable y.1)
    (uz : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable z.1)
    (p : P), base y = base z →
    (∀ q ∈ D, Away p q → (runTrial (sourceRows (readSource input reads) hb) Q sites back inside y).h q =
      (runTrial (sourceRows (readSource input reads) hb) Q sites back inside z).h q) →
    let s := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨y.1,uy⟩
    let t := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (readSource input reads s).cache.active r →
      Controls (initialVector input s) (initialVector input t) r ∧
      ∀ x : Slot, x.p = widen (packed r) → ∀ es, (input s).hide es x ↔ (input t).hide es x

def liveSource (secret : C → SecretKey)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (data : LiveData input reads hb Q sites back inside base raw release) :
    SourceData (readSource input reads) hb Q sites back inside base raw release where
  profile := data.profile
  cap := data.cap
  fields := data.fields
  agree := by
    intro y z uy uz p eq same r ne active
    let rows := sourceRows (readSource input reads) hb
    let s := indexAt rows Q sites back ⟨y.1,uy⟩
    let t := indexAt rows Q sites back ⟨z.1,uz⟩
    have ctrl := data.control y z uy uz p eq same r ne active
    have recs := vectorCache input (fun x => (reads x).requests) hb
    have replay := replayAt rows Q sites back inside hb data.visits (fun x => (recs x).2)
    have right := replay z uz r
    have keys : key z.2.1 z.2.2 = key y.2.1 y.2.2 :=
      (keyAt z).symm.trans ((congrArg secret eq.symm).trans (keyAt y))
    rw [keys] at right
    exact (reads s).liveAgreement (reads t) (replay y uy r) right hb ne same ctrl.1 ctrl.2

#print axioms liveSource
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
