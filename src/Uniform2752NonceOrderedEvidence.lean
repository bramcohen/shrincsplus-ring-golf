import Uniform2752NoncePhysicalEvidence
import Uniform2752NonceOrderedPhysical

/-! NonceWinnerRanks2752. -/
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

open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
open Count (physicalZeros vectorAt)

variable (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

theorem orderedPhysicalExtract :
    let rs := orderedRows d f hb
    ∀ (z : carrier rs Q sites × Half × Half)
      (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      (orderedCache d f t).success p →
      Count.Extracts (orderedCache d f t) p (vectorAt p (physicalZeros w.sk w.h p) w.h) := by
  intro rs z ok p t w success
  obtain ⟨a,yes⟩ := success
  change orderedTable d f t p = some a at yes
  have seen := (orderedPhysical d f hb Q sites back inside z ok p).2 a yes
  let l := vectorAt p (physicalZeros w.sk w.h p) w.h
  apply Count.columnRanks
  intro s pos _
  have labels : (orderedCache d f t).labels s = (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observe (some a) l s).1 := by
    change (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookup (orderedTable d f t) (ordinaryVector d.row t) s).1 = _
    rw [_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookupAt _ _ pos,yes]
    exact congrArg Prod.fst (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observeEq (l := ordinaryVector d.row t p) (m := l)
      (a := a) (orderedCovered d f yes) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun o j k i mem => (seen o j i (Finset.mem_filter.mp mem).2 k).symm) s)
  rw [labels]
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observe
  cases Count.Block.decode p s with
  | none => exact Or.inl rfl
  | some c => exact Or.inr ⟨c.owner,c.sector,c.step,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.live a c.owner c.sector,rfl⟩

#print axioms orderedPhysicalExtract
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
