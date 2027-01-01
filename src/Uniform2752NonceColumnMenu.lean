import Uniform2752NoncePreColumn
import Uniform2752NonceUndoWalk
import Uniform2752NonceSupplier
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


open _root_.Uniform2752.Reader.PlaceLayers (cls total allSched all_placed)
open _root_.Uniform2752.Reader.Prep.Measure (Snapshot)
open _root_.Uniform2752.Reader.Prep (Draw)


open Supplier (Cache Var Hide Supplied)
open _root_.Uniform2752.Reader.Prep.Measure (spare)

structure MenuSource where
  cache : Cache
  profile : P → Fin 3
  cap : ℕ → ℕ
  hide : Hide
  row : SignedRow Var
  raw : RawTable
  release : History size → Query → Bool

namespace MenuSource
variable {D : Finset Query} (m : MenuSource) (hb : Bank.book ⊆ D) (tab : Tab D)

def build : SignedRow Var :=
  let snap := UpperWalk.undo m.raw (extend D ∅ tab) D
  let d := {m.row.input with operand := upperOperand, upperRelease := m.release,
    chainPacket := snap.packet hb}
  {m.row with input := m.cache.install m.profile m.cap m.hide d}

theorem supplied :
    Supplied m.cache m.profile m.cap m.hide (m.build hb tab).menu :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem column {C : Type} {raw : C → RawTable}
    {release : C → History size → Query → Bool} {b : C}
    (coeff : m.raw = raw b) (same : m.release = release b) :
    PreColumn (UpperWalk.undo m.raw (extend D ∅ tab) D) hb raw release b
      (m.build hb tab).menu tab := by
  refine ⟨coeff,rfl,same,rfl,?_⟩
  intro q k hk _
  rw [pulledEq,UpperWalk.undoPlaced _ _ _ _ k hk]
  simp only [extend,dif_pos q.property]

#print axioms supplied
#print axioms column
end MenuSource

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (source : Member F T a D R → MenuSource) (hb : Bank.book ⊆ D)
variable [MemberTab (Member F T a D R) D]

def sourceRows (t : Member F T a D R) := (source t).build hb (MemberTab.tab t)

variable (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    {C : Type} (base : carrier (sourceRows source hb) Q sites × Half × Half → C)
    (raw : C → RawTable) (release : C → History size → Query → Bool)

theorem beforeSource
    (fields : ∀ (z : carrier (sourceRows source hb) Q sites × Half × Half)
      (u : (installedDraw (sourceRows source hb) Q sites back).usable z.1),
      let t := indexAt (sourceRows source hb) Q sites back ⟨z.1,u⟩
      (source t).raw = raw (base z) ∧ (source t).release = release (base z)) :
    BeforeColumns (sourceRows source hb) Q sites back base hb raw release := by
  intro z u
  let t := indexAt (sourceRows source hb) Q sites back ⟨z.1,u⟩
  exact ⟨spare Unit,_,(source t).column hb (MemberTab.tab t) (fields z u).1 (fields z u).2⟩

#print axioms beforeSource
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
