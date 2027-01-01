import Uniform2752NonceGrantMessages
import ReaderPhysicalControlReplay2752

/-! Reduce agreement to active control certificates and common base fields. See NonceCount2752.md. -/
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

def grantInput (t : Member F T a D R) : MenuSource :=
  let m := input t
  {m with hide := grantHide m.profile m.cap (ordinaryHash t)}

def grantSource := examinedSource (grantInput input)

variable (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier (sourceRows (grantSource input) hb) Q sites × Half × Half → C)

    (raw : C → RawTable) (release : C → History size → Query → Bool)

structure GrantData where
  profile : C → P → Fin 3
  cap : C → ℕ → ℕ
  fields : ∀ (z : carrier (sourceRows (grantSource input) hb) Q sites × Half × Half)
    (u : (installedDraw (sourceRows (grantSource input) hb) Q sites back).usable z.1),
    let t := indexAt (sourceRows (grantSource input) hb) Q sites back ⟨z.1,u⟩
    (input t).raw = raw (base z) ∧ (input t).release = release (base z) ∧
      (input t).profile = profile (base z) ∧ (input t).cap = cap (base z)
  trace : ∀ t p, (grantSource input t).cache.active p →
    Certified (initialVector input t) p

def grantTrace (messages : ∀ r m, msg r m ∈ D)
    (data : GrantData input hb Q sites back base raw release) :
    TraceData (examinedInput (grantInput input)) (examinedReads (grantInput input))
      hb Q sites back inside base raw release where
  visits := examinedVisits (grantInput input) hb Q
  profile := data.profile
  cap := data.cap
  fields := data.fields
  trace := data.trace
  hidden := by
    intro y z uy uz p eq same r ne active x pos es
    let rows := sourceRows (grantSource input) hb
    let s := indexAt rows Q sites back ⟨y.1,uy⟩
    let t := indexAt rows Q sites back ⟨z.1,uz⟩
    change grantHide (input s).profile (input s).cap (ordinaryHash s) es x ↔
      grantHide (input t).profile (input t).cap (ordinaryHash t) es x
    have left := (data.fields y uy).2.2
    have right := (data.fields z uz).2.2
    have k : (input s).profile = data.profile (base y) := left.1
    have A : (input s).cap = data.cap (base y) := left.2
    have l : (input t).profile = data.profile (base z) := right.1
    have B : (input t).cap = data.cap (base z) := right.2
    rw [k,A,l,B,eq,memberHide rows Q sites back inside messages y z uy uz p same]

def grantInfo (messages : ∀ r m, msg r m ∈ D) (secret : C → SecretKey)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (data : GrantData input hb Q sites back base raw release) :
    SourceData (grantSource input) hb Q sites back inside base raw release :=
  let d := grantTrace input hb Q sites back inside base raw release messages data
  liveSource (examinedInput (grantInput input)) (examinedReads (grantInput input))
    hb Q sites back inside base raw release secret keyAt
    (TraceData.live _ _ hb Q sites back inside base raw release secret keyAt d)

#print axioms grantTrace
#print axioms grantInfo
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
