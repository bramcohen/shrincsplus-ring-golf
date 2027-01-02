import Uniform2752NonceWinnerOverlay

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
open Count (Snapshot)
open RiscvZkvm.Rv64
open Physical (Slot)
open Uniform2754.Calls.Wire (Ring)

structure PointOwner where
  seed : Loc → BitVec 256
  start : P → MachineState
  higher : P → Prop
  one : Slot → Lab → BitVec 256
  two : Slot → Slot → Lab → Lab → BitVec 256

namespace PointOwner
variable (X : PointOwner) (h : Hash)

def table : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.Table := fun p =>
  _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros X.seed h p) h (X.start p) (X.higher p)

def vector : Count.Vectors := fun p => Count.vectorAt p (ordinaryZeros X.seed h p) h

def requests := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.cache (X.table h) (X.vector h) X.one X.two

def quarter (x : Ring) : Prop :=
  ∃ p, (X.requests h).active p ∧ ∃ r, X.table h p = some r ∧
    ∃ (o : Count.Owner p) (u : Fin 6) (b : 2 ≤ u.val) (i : Count.Rank p u),
      r.present o u i ∧ x = packets p (ordinaryZeros X.seed h p) (Count.cell o b i)

structure Fits (m : Menu Supplier.Var) : Prop where
  fixed : DirectGate.Fixed m
  visits : m.visits = (X.requests h).examined
  active : m.active = (X.requests h).active
  record : ∀ p, ¬ (X.requests h).active p → RecordsLeaf m p
  exam : ∀ x, X.quarter h x → m.examined x

theorem covered {p : P} {r : Snapshot p} (yes : X.table h p = some r) : r.Covered := by
  dsimp only [table,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed] at yes
  obtain ⟨i,ok,eq⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
  exact eq ▸ ok.2.2.1

variable {X h} {m : Menu Supplier.Var}

theorem Fits.examinedRank (fit : X.Fits h m) {p : P} (live : (X.requests h).active p)
    {r : Snapshot p} (yes : X.table h p = some r) :
    ∀ o u i, r.present o u i → ExaminedRank m X.seed h p o u i := by
  intro o u i mem
  let cells := packets p (ordinaryZeros X.seed h p)
  have cover : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.QuarterCoverage r (fun j => m.examined (cells j)) := by
    intro w v b j hj
    exact fit.exam _ ⟨p,live,r,yes,w,v,b,j,hj,rfl⟩
  have active : m.active p := by rw [fit.active]; exact live
  exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.rankMembers (H := fun x => h (ringQuery x)) (v := fun j => h (ringQuery (cells j)))
    (R := X.table h) (L := X.vector h) (one := X.one) (two := X.two)
    (m := m) (g := h) (o := o) fit.visits live active yes rfl cover (X.covered h yes) i mem

#print axioms covered
#print axioms Fits.examinedRank
end PointOwner
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
