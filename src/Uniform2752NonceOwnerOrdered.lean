import Uniform2752NonceOwnerActive
import Uniform2752NonceOrderedData

/-! See ReaderOwnerOrdered2752. -/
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
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]


open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Physical (Slot)
open Count (Snapshot)

open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept LocalSeek)
open ReturnChoice.Source (Receipt paidReceipt)
variable (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ) (t : Member F T a D R)

def ReachedStart : Prop :=
  let s := issuedSource (orderedData d f) hb Q t
  ∀ (w : Trial Empty) m z, s.Reached D w m z →
    ∀ q, q = issuedKey w m z → ∀ l : Receipt, l.At s w m q z →
    l.Calls → PaidKept l.x → s.menu.active l.x.p →
      LocalSeek l.x.p (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result l.x .ht0).2.2 (f.start t l.x.p) ∧
      ∃ input : ShrincsGolf.Input legacy2752.sizes .sign,
        _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) (f.start t l.x.p)

theorem orderedObservation (start : ReachedStart d f hb Q t) :
    (issuedSource (orderedData d f) hb Q t).ReachedObservation D := by
  intro w m z reach q key l al calls kept active
  obtain ⟨seek,input,high⟩ := start w m z reach q key l al calls kept active
  have live : (orderedCache d f t).active l.x.p := active
  obtain ⟨e,yes⟩ := live.1
  exact ⟨f.start t l.x.p,input,f.higher t l.x.p,e,seek,high,yes,
    orderedExamined d f hb Q t l.x.p live yes⟩

theorem orderedCatalog (start : ReachedStart d f hb Q t)
    {w : Trial Empty} {m : Message} {z : Signature size}
    (reach : (issuedSource (orderedData d f) hb Q t).Reached D w m z) :
    let data := withReachedCatalogBy (orderedData d f) hb Q paidReceipt
    (issuedSource data hb Q t).CatalogProof D w m z (directRows data hb t).signing.rows := by
  dsimp only
  rw [issuedSource_unchangedBy,reachedRowsBy]
  exact reach.observedCatalog hb (directFixed (orderedData d f) hb Q t) rfl
    (orderedObservation d f hb Q t start)

#print axioms orderedObservation
#print axioms orderedCatalog
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
