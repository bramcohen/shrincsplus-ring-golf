import Uniform2752NoncePrefixIssued
import ReaderUndoPrefixMask2752

/-! ReaderIssuedUndoMask2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (undoKeep undo_prefixMask)
open PopulationScope (domain bank sites trials messages)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} (a : Adversary size) (Q : ℕ) {R : Type} [Fintype R]
    [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a (domain a Q) R))
    (f : OwnerInputs (Member F T a (domain a Q) R))

theorem issuedSource_undoMask (t : Member F T a (domain a Q) R) :
    let hb := bank a Q
    let s := issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t
    s.PrefixMask (domain a Q) (undoKeep a Q input s) := by
  intro hb s
  let g := offerInputs input f
  refine undo_prefixMask a Q input s (directFixed (paidOrderedData d g hb Q) hb Q t)
    rfl ?_ ?_
  · intro p inactive r pos low
    exact Or.inr ⟨p,inactive,r,pos,low,rfl⟩
  · intro x eligible active
    have live : (orderedCache d g t).active x.p := active
    obtain ⟨e,yes⟩ := live.1
    obtain ⟨seek,high,_⟩ := ownerStartAt_spec input x.p (offerCarry t x.p)
    rw [offerCarry_eq (t := t) eligible] at seek
    exact ⟨g.start t x.p,input,g.higher t x.p,e,seek,high,yes,
      orderedExamined d g hb Q t x.p live yes⟩

def undoData : DirectData (Member F T a (domain a Q) R) :=
  { d with accepted := fun t => undoKeep a Q input
      (issuedSource (paidOrderedData d (offerInputs input f) (bank a Q) Q) (bank a Q) Q t) }

theorem issuedEvidence_of_undoMask
    (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q)) :
    IssuedEvidence (paidOrderedRows (undoData a Q input d f) (offerInputs input f) (bank a Q) Q)
      Q (sites a Q) back (trials a Q) := by
  apply issuedEvidence_of_prefixMask input (undoData a Q input d f) f (bank a Q) Q
    (sites a Q) back (trials a Q) (messages a Q)
  intro t
  exact issuedSource_undoMask a Q input d f t

#print axioms issuedSource_undoMask
#print axioms issuedEvidence_of_undoMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
