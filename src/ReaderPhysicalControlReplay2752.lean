import ReaderPhysicalControl2752

/-! ReaderPhysicalControl2752.md. Use a path certificate only on active records. -/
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
open Count.Vectors (resultAt controlsOfResult)
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)


open Count.Vectors (Plan)

def Certified (L : Count.Vectors) (p : P) : Prop :=
  ∃ (a : Plan p) (yes : L.success p), a.covered L yes ∧
    a.run (L p) = resultAt p (L p) ∧
    ∀ (sk : SecretKey) (q : Hash),
      let T := Count.vectorAt p (Count.physicalZeros sk q p) q
      a.run T = resultAt p T

theorem controlReplay (hb : Bank.book ⊆ D) (visit : LiveVisits rows Q)
    (recLeaf : ∀ (t : Member F T a D R) (p : P), ¬ (rows t).menu.active p →
      RecordsLeaf (rows t).menu p)
    (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1)
    (p : P)
    (cert : ∀ t p, (rows t).menu.active p → Certified (ordinaryVector rows t) p) :
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    let h := (runTrial rows Q sites back inside z).h
    resultAt p (ordinaryVector rows t p) =
      resultAt p (Count.vectorAt p (Count.physicalZeros (key z.2.1 z.2.2) h p) h) := by
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let G := B.gate ω z.2.1 z.2.2
  have attach : Attached (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t))
      (key z.2.1 z.2.2) G :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps G D (runTrial rows Q sites back inside z).h := lastKeeps B ω z.2.1 z.2.2
  by_cases active : (rows t).menu.active p
  · obtain ⟨a,yes,path,observed,correct⟩ := cert t p active
    have replay := replayAt rows Q sites back inside hb visit recLeaf z u p
    exact observed.symm.trans ((a.transfer yes path (replay yes)).trans
      (correct (key z.2.1 z.2.2) (runTrial rows Q sites back inside z).h))
  · have off : ¬ (compiled rows Q t).menu.active p := active
    exact congrArg (resultAt p) (inactiveVector attach keep hb off (recLeaf t p active)).symm

#print axioms controlReplay
end SignedRow

namespace SignedRow
open Count.Vectors (resultAt controlsOfResult)
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (input : Member F T a D R → MenuSource)
variable [MemberTab (Member F T a D R) D]
    (reads : ∀ t, VectorReads (initialVector input t))

open Physical (Slot packed)
open Uniform2754.Calls.Wire (widen)
variable (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half → C)

    (raw : C → RawTable) (release : C → History size → Query → Bool)

structure TraceData where
  visits : LiveVisits (sourceRows (readSource input reads) hb) Q
  profile : C → P → Fin 3
  cap : C → ℕ → ℕ
  fields : ∀ (z : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half)
    (u : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable z.1),
    let t := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨z.1,u⟩
    (readSource input reads t).raw = raw (base z) ∧ (readSource input reads t).release = release (base z) ∧
      (readSource input reads t).profile = profile (base z) ∧ (readSource input reads t).cap = cap (base z)
  trace : ∀ t p, (readSource input reads t).cache.active p →
    Certified (initialVector input t) p
  hidden : ∀ (y z : carrier (sourceRows (readSource input reads) hb) Q sites × Half × Half)
    (uy : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable y.1)
    (uz : (installedDraw (sourceRows (readSource input reads) hb) Q sites back).usable z.1)
    (p : P), base y = base z →
    (∀ q ∈ D, Away p q → (runTrial (sourceRows (readSource input reads) hb) Q sites back inside y).h q =
      (runTrial (sourceRows (readSource input reads) hb) Q sites back inside z).h q) →
    let s := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨y.1,uy⟩
    let t := indexAt (sourceRows (readSource input reads) hb) Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (readSource input reads s).cache.active r →
      ∀ x : Slot, x.p = widen (packed r) → ∀ es, (input s).hide es x ↔ (input t).hide es x


def TraceData.live (secret : C → SecretKey)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (data : TraceData input reads hb Q sites back inside base raw release) :
    LiveData input reads hb Q sites back inside base raw release where
  visits := data.visits
  profile := data.profile
  cap := data.cap
  fields := data.fields
  control := by
    intro y z uy uz p eq same r ne active
    refine ⟨?_,data.hidden y z uy uz p eq same r ne active⟩
    let rows := sourceRows (readSource input reads) hb
    have recs := vectorCache input (fun x => (reads x).requests) hb
    have replay := controlReplay rows Q sites back inside hb data.visits (fun x => (recs x).2)
    have left := replay y uy r data.trace
    have right := replay z uz r data.trace
    have keys : key z.2.1 z.2.2 = key y.2.1 y.2.2 :=
      (keyAt z).symm.trans ((congrArg secret eq.symm).trans (keyAt y))
    try dsimp only at left right
    rw [keys] at right
    have v := Count.vectorAway hb (key y.2.1 y.2.2) ne same
    apply controlsOfResult
    exact left.trans ((congrArg (resultAt r) v).trans right.symm)

#print axioms TraceData.live
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
