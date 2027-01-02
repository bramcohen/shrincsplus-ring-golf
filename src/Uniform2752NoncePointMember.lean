import Uniform2752NoncePointCache

/-! NoncePointCache2752. -/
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

open Short2755.Primary.RootGame.FitsCert (P)
open Count (Snapshot Ordered)
open RiscvZkvm.Rv64
open Physical (Slot)
open Uniform2754.Calls.Wire (Ring)
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)

def pointAt (t : Member F T a D R) : PointOwner :=
  ⟨(d.row t).seed,f.start t,f.higher t,f.one t,f.two t⟩

theorem pointAt_fits (t : Member F T a D R) :
    (pointAt d f t).Fits (ordinaryHash t) (compiled (orderedRows d f hb) Q t).menu where
  fixed := directFixed (orderedData d f) hb Q t
  visits := rfl
  active := rfl
  record p no a pos low := Or.inr ⟨p,no,a,pos,low,rfl⟩
  exam _ hit := Or.inr hit

theorem pointAt_requests (t : Member F T a D R) :
    (pointAt d f t).requests (ordinaryHash t) = orderedCache d f t := rfl

theorem pointAt_quarter (t : Member F T a D R) :
    (pointAt d f t).quarter (ordinaryHash t) = (orderedData d f).quarterExam t := rfl

#print axioms pointAt_fits
#print axioms pointAt_requests
#print axioms pointAt_quarter
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
