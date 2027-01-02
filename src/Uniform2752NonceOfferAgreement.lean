import Uniform2752NonceAwayEligibility
import Uniform2752NonceOrderedAgreement
import Uniform2752NoncePaidInactive

/-! NonceAwayEligibility2752. -/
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
    [MemberTab (Member F T a D R) D]


open RiscvZkvm.Rv64
open Physical (Slot)
open Count (Snapshot)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnedOffer NormalizedOffer deterministic_normalized_observation)
open ReturnChoice.Source (EligiblePaid)

open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ReturnChoice.Source (RelatedUpper relatedOfScheduled)
variable (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)
    {E : Type}

theorem directBackground :
    let rs := directRows d hb
    ∀ (z : carrier rs Q sites × Half × Half)
      (ok : (installedDraw rs Q sites back).usable z.1),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      TopReplay.Scheduled t.val.2.1.1 (ordinaryHash t) w.h ∧
        ∀ q, DirectGate.Direct q → w.h q = ordinaryHash t q := by
  intro rs z ok t w
  let B := installedDraw rs Q sites back
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  have attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      w.sk (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2
  exact ⟨TopReplay.scheduled attach keep hb rfl,
    fun _ dir => DirectGate.read attach keep hb (directFixed d hb Q t) dir⟩

theorem offerStartAcross {s t : Member F T a D R} {p r : P}
    (raw : s.val.2.1.1 = t.val.2.1.1)
    (rel : RelatedUpper s.val.2.1.1 p (ordinaryHash s) (ordinaryHash t))
    (up : (offerInputs input f).higher s r) :
    (offerInputs input f).start s r = (offerInputs input f).start t r ∧
    (offerInputs input f).higher t r := by
  obtain ⟨x,pos,ex⟩ := up
  obtain ⟨y,place,ey,carry⟩ := ex.moveAway rel
  rw [raw] at ey
  refine ⟨?_,y,place.trans pos,ey⟩
  change jointOwnerStartAt input r (offerCarry s r) = jointOwnerStartAt input r (offerCarry t r)
  apply congrArg (jointOwnerStartAt input r)
  apply Fin.ext
  have left := offerCarry_eq (t := s) ex
  have right := offerCarry_eq (t := t) ey
  rw [pos] at left
  rw [place,pos] at right
  exact left.trans (carry.trans right.symm)

variable (u : PoolReadout (installedDraw (orderedRows d (offerInputs input f) hb) Q sites back) a sites E)

theorem offerTransport : OwnerTransport d (offerInputs input f) hb Q sites back inside u := by
  unfold OwnerTransport
  intro rs B tr y z uy uz p eq same s t r ne active
  let data := orderedData d (offerInputs input f)
  have raw : s.val.2.1.1 = t.val.2.1.1 :=
    (directRaw data hb Q sites back u y uy).trans
      ((congrArg PoolReadout.raw eq).trans (directRaw data hb Q sites back u z uz).symm)
  have left := directBackground data hb Q sites back inside y uy
  have right := directBackground data hb Q sites back inside z uz
  have sched : TopReplay.Scheduled s.val.2.1.1 (ordinaryHash t) (tr z).h := by
    rw [raw]
    exact right.1
  have rel := relatedOfScheduled hb left.1 sched left.2 right.2 same
  obtain ⟨a,yes⟩ := active.1
  change orderedTable d (offerInputs input f) s r = some a at yes
  dsimp only [orderedTable,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed] at yes
  obtain ⟨_,check,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
  exact offerStartAcross input f raw rel check.2.1

theorem offerAgreement (messages : ∀ r m, msg r m ∈ D) :
    DirectAgreement (orderedData d (offerInputs input f)) hb Q sites back inside u :=
  orderedAgreement d (offerInputs input f) hb Q sites back inside u messages
    (offerTransport input d f hb Q sites back inside u)

#print axioms directBackground
#print axioms offerStartAcross
#print axioms offerTransport
#print axioms offerAgreement
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
