import Uniform2752NonceOrderedPhysical
import Uniform2752NonceGrantMessages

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

open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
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
    {E : Type} (u : PoolReadout (installedDraw (orderedRows d f hb) Q sites back) a sites E)

def OwnerTransport : Prop :=
  let rs := orderedRows d f hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  ∀ (y z : carrier rs Q sites × Half × Half) (uy : B.usable y.1) (uz : B.usable z.1)
    (p : P), (u.index y).1 = (u.index z).1 →
    (∀ q ∈ D, Away p q → (tr y).h q = (tr z).h q) →
    let s := indexAt rs Q sites back ⟨y.1,uy⟩
    let t := indexAt rs Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (orderedCache d f s).active r →
      f.start s r = f.start t r ∧ f.higher t r

theorem orderedAgreement (messages : ∀ r m, msg r m ∈ D)
    (carry : OwnerTransport d f hb Q sites back inside u) :
    DirectAgreement (orderedData d f) hb Q sites back inside u := by
  unfold DirectAgreement
  intro rs B tr y z uy uz p eq same s t r ne active
  have left := orderedPhysical d f hb Q sites back inside y uy r
  have right := orderedPhysical d f hb Q sites back inside z uz r
  dsimp only at left right
  have keyEq : (tr y).sk = (tr z).sk :=
    (u.secretAt y).symm.trans ((congrArg PoolReadout.secret eq).trans (u.secretAt z))
  have vec : vectorAt r (physicalZeros (tr y).sk (tr y).h r) (tr y).h =
      vectorAt r (physicalZeros (tr z).sk (tr z).h r) (tr z).h := by
    rw [keyEq]
    exact Count.vectorAway hb _ ne same
  have foc : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused r (physicalZeros (tr y).sk (tr y).h r) (tr y).h =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused r (physicalZeros (tr z).sk (tr z).h r) (tr z).h := by
    rw [keyEq]
    exact focusedAway hb _ ne same
  obtain ⟨start,up⟩ := carry y z uy uz p eq same r ne active
  obtain ⟨a,ha⟩ := active.1
  change orderedTable d f s r = some a at ha
  have good : f.higher s r := by
    have seen := ha
    dsimp only [orderedTable,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed] at seen
    obtain ⟨_,check,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome seen
    exact check.2.1
  have yes : orderedTable d f t r = some a := by
    refine right.1.symm.trans (Eq.trans ?_ (left.1.trans ha))
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed
    rw [foc,vec,start,propext (iff_of_true good up)]
  have labels (x : Slot) (pos : x.p = widen (packed r)) :
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookup (orderedTable d f s) (ordinaryVector d.row s) x =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookup (orderedTable d f t) (ordinaryVector d.row t) x := by
    rw [_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookupAt _ _ pos,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.lookupAt _ _ pos,ha,yes]
    apply _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observeEq (orderedCovered d f ha) (fun _ _ => rfl) (fun _ _ => rfl)
    intro o j k i mem
    have live := (Finset.mem_filter.mp mem).2
    exact (left.2 a ha o j i live k).symm.trans
      ((congrArg (fun L => L o j k i) vec).trans (right.2 a yes o j i live k))
  refine ⟨iff_of_true ⟨a,ha⟩ ⟨a,yes⟩,fun x pos => congrArg Prod.fst (labels x pos),
    fun x pos => congrArg Prod.snd (labels x pos),?_⟩
  intro x pos es
  have hide := memberHide rs Q sites back inside messages y z uy uz p same d.profile d.cap
  exact Iff.of_eq (congrArg (fun h : Supplier.Hide => h es x) hide)

#print axioms orderedAgreement
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
