import Uniform2752NonceOrderedData
import Uniform2752NonceAwayVector

/-! NonceOrderedAgreement2752. -/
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

theorem focusedAway {D : Finset Query} {p z : P} {g h : Hash}
    (hb : Bank.book ⊆ D) (sk : SecretKey) (ne : z ≠ p)
    (same : ∀ q ∈ D, Away p q → g q = h q) :
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused z (physicalZeros sk g z) g = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused z (physicalZeros sk h z) h := by
  have word (r : Ring) (pos : r.p = widen (packed z)) : g (ringQuery r) = h (ringQuery r) := by
    apply same _ (hb (Bank.included rfl))
    intro e
    have eq := Option.some.inj ((Count.ringRowAt r pos).symm.trans e)
    exact ne (Uniform2752.Reuse.Mask.Addr.leaf.inj eq)
  rw [Count.localZeros hb (Count.readsOff ne same) sk]
  funext q
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused
  split
  · exact word _ rfl
  · split
    · rename_i yes
      rcases yes with pub | ⟨r,pos,_,rfl⟩
      · exact same _ (hb (Bank.included pub.1.1)) (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAway pub ne)
      · exact word r pos
    · rfl

variable (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

theorem orderedPhysical :
    let rs := orderedRows d f hb
    ∀ (z : carrier rs Q sites × Half × Half)
      (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (physicalZeros w.sk w.h p) w.h (f.start t p) (f.higher t p) =
          orderedTable d f t p ∧
      ∀ r : Snapshot p, orderedTable d f t p = some r →
        ∀ o j i, r.present o j i → ∀ k,
          vectorAt p (physicalZeros w.sk w.h p) w.h o j k i = ordinaryVector d.row t p o j k i := by
  intro rs z ok p t w
  let B := installedDraw rs Q sites back
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  have attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      w.sk (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2
  have fixed := directFixed (orderedData d f) hb Q t
  by_cases active : (orderedCache d f t).active p
  · constructor
    · obtain ⟨r,yes⟩ := active.1
      have seen := orderedExamined d f hb Q t p active yes
      rw [yes]
      dsimp only [orderedTable,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed] at yes
      obtain ⟨_,check,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
      exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved attach keep hb fixed yes check.2.1 seen
    · intro r yes o j i mem k
      exact examinedVector attach keep hb (orderedExamined d f hb Q t p active yes o j i mem) k
  · have off : ¬ (compiled rs Q t).menu.active p := active
    have recd : RecordsLeaf (compiled rs Q t).menu p :=
      fun a pos low => Or.inr ⟨p,active,a,pos,low,rfl⟩
    refine ⟨_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.inactiveObserved attach keep hb off fixed recd (f.start t p) (f.higher t p),?_⟩
    intro r yes o j i mem k
    rw [inactiveVector attach keep hb off recd] <;> rfl

#print axioms focusedAway
#print axioms orderedPhysical
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
