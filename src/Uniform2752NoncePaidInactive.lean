import Uniform2752NonceMemberCarry
import Uniform2752NonceOwnerRanks
import Uniform2752NonceNormalizedStart

/-! NonceOfferObservation2752. The installed offer uses no receipt. -/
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

variable (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))

def offerInputs : OwnerInputs (Member F T a D R) :=
  { f.withCarry input offerCarry with
    higher := fun t p => ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x }

theorem offered_to_eligiblePaid (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) :
    let rs := directRows d hb
    ∀ (z : carrier rs Q sites × Half × Half)
      (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      Offered w.sk w.h p →
        ∃ (x : Paid) (v u : MachineState), x.sk = w.sk ∧ x.h = w.h ∧ x.p = p ∧
          ReturnedOffer x v u ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x := by
  intro rs z ok p t w out
  let B := installedDraw rs Q sites back
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  have attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      w.sk (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2
  have coeff : TopReplay.CoeffAt w.sk t.val.2.1.1 w.h :=
    installedCoeff rs Q sites back ω z.2.1 z.2.2
  obtain ⟨x,v,u,sk,hash,rfl,_,ret⟩ := out
  have el : EligiblePaid t.val.2.1.1 (ordinaryHash t) x := by
    refine ⟨ReturnChoice.Source.ReturnedOffer.cut ret,?_⟩
    rw [sk,hash]
    exact ⟨TopReplay.trueLeaf attach keep hb coeff rfl,coeff,
      TopReplay.scheduled attach keep hb rfl,fun _ h =>
        DirectGate.read attach keep hb
          (directFixed d hb Q t) h⟩
  exact ⟨x,v,u,sk,hash,rfl,ret,el⟩

#print axioms offered_to_eligiblePaid

theorem inactiveSuccessOfObservation (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) (obs : NormalizedOffer input) :
    let rs := directRows d hb
    ∀ (z : carrier rs Q sites × Half × Half)
      (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      ¬ (rs t).menu.active p → Offered w.sk w.h p →
        ∃ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (Count.physicalZeros w.sk w.h p) w.h
          ((offerInputs input f).start t p) ((offerInputs input f).higher t p) = some r := by
  intro rs z ok p t w _ out
  obtain ⟨x,v,u,sk,hash,rfl,ret,el⟩ := offered_to_eligiblePaid
    d hb Q sites back inside z ok p out
  obtain ⟨seek,high⟩ := jointOwnerStartAt_spec input x.p (offerCarry t x.p)
  rw [offerCarry_eq el] at seek
  have up : (offerInputs input f).higher t x.p := ⟨x,rfl,el⟩
  have hit := obs x v u _ ret seek high _ up
  rw [sk,hash] at hit
  exact hit

theorem paidInactiveSuccessOfObservation (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) (obs : NormalizedOffer input) :
    PaidInactiveSuccess d (offerInputs input f) hb Q sites back inside :=
  inactiveSuccessOfObservation input (paidOrderedData d (offerInputs input f) hb Q) f
    hb Q sites back inside obs

theorem paidInactiveSuccess (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) :
    PaidInactiveSuccess d (offerInputs input f) hb Q sites back inside :=
  paidInactiveSuccessOfObservation input d f hb Q sites back inside
    (deterministic_normalized_observation input)

#print axioms inactiveSuccessOfObservation
#print axioms paidInactiveSuccessOfObservation
#print axioms paidInactiveSuccess
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
