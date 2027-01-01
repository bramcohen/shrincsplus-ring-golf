import Uniform2752NonceVectorRanks
import Uniform2752NonceSourceData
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



open Physical (Slot packed)
open Uniform2754.Calls.Wire (widen Ring)
open Count (Vectors)

structure VectorRequests (L : Vectors) where
  chosen : Slot → Option Lab
  unary : (s : Slot) → List {a : Lab // a ∈ L.lookup s}
  binary : (s t : Slot) → List ({a : Lab // a ∈ L.lookup s} ×
    {a : Lab // a ∈ L.lookup t})
  readOne : Slot → Lab → BitVec 256
  readPair : Slot → Slot → Lab → Lab → BitVec 256

def VectorRequests.cache {L : Vectors} (u : VectorRequests L) : Supplier.Cache where
  success := L.success
  labels := L.lookup
  chosen := u.chosen
  unary := u.unary
  binary := u.binary
  readOne := u.readOne
  readPair := u.readPair

def extraRecorded (c : Supplier.Cache) (q : Query) :=
  ∃ p : P, ¬ c.active p ∧ ∃ r : Ring, r.p = widen (packed p) ∧
    (r.row = 0 ∨ r.degree.val < 7) ∧ q = ringQuery r

theorem noExtra {c : Supplier.Cache} {p : P} (yes : c.active p) (r : Ring)
    (pos : r.p = widen (packed p)) : ¬ extraRecorded c (ringQuery r) := by
  rintro ⟨z,no,u,tag,_,eq⟩
  have same := Physical.ring_inj eq
  subst u
  have e : z = p := Physical.position_inj (tag.symm.trans pos)
  exact no (e.symm ▸ yes)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (input : Member F T a D R → MenuSource)
variable [MemberTab (Member F T a D R) D]

def initialVector := ordinaryVector (fun t => (input t).row)

variable (req : ∀ t, VectorRequests (initialVector input t))

def vectorSource (t : Member F T a D R) : MenuSource :=
  let m := input t
  let c := (req t).cache
  let d := m.row.input
  {m with cache := c, row := {m.row with input :=
    {d with recorded := fun q => d.recorded q ∨ extraRecorded c q}}}

theorem vectorCache (hb : Bank.book ⊆ D) :
    VectorCache (sourceRows (vectorSource input req) hb) (fun t => (vectorSource input req t).cache) := by
  intro t
  refine ⟨⟨fun _ => Iff.rfl,fun _ => rfl⟩,?_⟩
  intro p off r pos low
  exact Or.inr ⟨p,off,r,pos,low,rfl⟩

#print axioms vectorCache
end SignedRow
#print axioms noExtra
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
