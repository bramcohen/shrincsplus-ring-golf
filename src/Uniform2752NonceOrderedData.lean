import Uniform2752NonceDirectCache
import Uniform2752NonceOrderedVisits
import Uniform2752NonceFocusedReplay

/-! Ordered observations on the direct data. See NonceOrderedVisits2752. -/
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


open RiscvZkvm.Rv64
open Physical (Slot)
open Count (Snapshot)

structure OwnerInputs (M : Type) where
  start : M → P → MachineState
  higher : M → P → Prop
  one : M → Slot → Lab → BitVec 256
  two : M → Slot → Slot → Lab → Lab → BitVec 256

variable (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))

def orderedTable (t : Member F T a D R) : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.Table := fun p =>
  let h := ordinaryHash t
  _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros (d.row t).seed h p) h (f.start t p) (f.higher t p)

def orderedCache (t : Member F T a D R) :=
  _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.cache (orderedTable d f t) (ordinaryVector d.row t) (f.one t) (f.two t)

def orderedData : DirectData (Member F T a D R) :=
  {d with cache := orderedCache d f
          quarterExam := fun t x =>
            ∃ p, (orderedCache d f t).active p ∧ ∃ r, orderedTable d f t p = some r ∧
              ∃ (o : Count.Owner p) (u : Fin 6) (h : 2 ≤ u.val) (i : Count.Rank p u),
                r.present o u i ∧ x = packets p (ordinaryZeros (d.row t).seed (ordinaryHash t) p)
                  (Count.cell o h i)}

theorem orderedCovered {t : Member F T a D R} {p : P} {r : Snapshot p}
    (yes : orderedTable d f t p = some r) : r.Covered := by
  dsimp only [orderedTable,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed] at yes
  obtain ⟨i,ok,eq⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
  exact eq ▸ ok.2.2.1

variable (hb : Bank.book ⊆ D) (Q : ℕ)
abbrev orderedRows := directRows (orderedData d f) hb

theorem orderedExtract (t : Member F T a D R) (p : P)
    (yes : (orderedCache d f t).success p) :
    Count.Extracts (orderedCache d f t) p (ordinaryVector (orderedRows d f hb) t p) := by
  obtain ⟨r,ok⟩ := yes
  exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.extract (b := orderedCache d f t) (ordinaryVector d.row t) ok (fun _ => rfl)

theorem orderedExamined (t : Member F T a D R) (p : P)
    (active : (orderedCache d f t).active p) {r : Snapshot p}
    (yes : orderedTable d f t p = some r) :
    ∀ o u i, r.present o u i →
      ExaminedRank (compiled (orderedRows d f hb) Q t).menu (d.row t).seed (ordinaryHash t) p o u i := by
  intro o u i mem
  let m := (compiled (orderedRows d f hb) Q t).menu
  let g := ordinaryHash t
  let cells := packets p (ordinaryZeros (d.row t).seed g p)
  have cover : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.QuarterCoverage r (fun j => m.examined (cells j)) := by
    intro w v h j hj
    exact Or.inr ⟨p,active,r,yes,w,v,h,j,hj,rfl⟩
  exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.rankMembers (H := fun x => g (ringQuery x)) (v := fun j => g (ringQuery (cells j)))
    (R := orderedTable d f t) (L := ordinaryVector d.row t) (one := f.one t) (two := f.two t)
    (m := m) (g := g) (o := o) rfl active active yes rfl cover (orderedCovered d f yes) i mem

variable (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (orderedRows d f hb) Q sites back) a sites E)

/-- NonceMixedInactive2752. Transfer an installed observation at a reached offer. -/
theorem orderedInactive
    (installed :
      let rs := orderedRows d f hb
      ∀ (z : carrier rs Q sites × Half × Half)
        (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
        let t := indexAt rs Q sites back ⟨z.1,ok⟩
        let w := runTrial rs Q sites back inside z
        ¬ (rs t).menu.active p → Offered w.sk w.h p →
          ∃ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (Count.physicalZeros w.sk w.h p) w.h
            (f.start t p) (f.higher t p) = some r) :
    InactiveOffers (orderedData d f) hb Q sites back inside := by
  unfold InactiveOffers
  intro rs z ok p t w off out
  let B := installedDraw rs Q sites back
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  have attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      w.sk (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2
  have inactive : ¬ (compiled rs Q t).menu.active p := off
  have record : RecordsLeaf (compiled rs Q t).menu p :=
    fun a pos low => Or.inr ⟨p,off,a,pos,low,rfl⟩
  have replay := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.inactiveObserved attach keep hb inactive
    (directFixed (orderedData d f) hb Q t) record (f.start t p) (f.higher t p)
  obtain ⟨r,yes⟩ := installed z ok p off out
  exact ⟨r,replay.symm.trans yes⟩

#print axioms orderedInactive

theorem orderedRanks (ok : DirectAgreement (orderedData d f) hb Q sites back inside u)
    (offers : InactiveOffers (orderedData d f) hb Q sites back inside) :
    ReadoutRanks (orderedRows d f hb) Q sites back inside hb u
      (directCache (orderedData d f) hb Q sites back inside u ok) :=
  directRanks (orderedData d f) hb Q sites back inside u ok offers (orderedExtract d f hb)

#print axioms orderedCovered
#print axioms orderedExtract
#print axioms orderedExamined
#print axioms orderedRanks
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
