import Uniform2752NonceWinnerColumns
import Uniform2752NonceCarryCongruence

/-! NonceOverlayCarry2752. -/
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
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open Short2755.Primary.RootGame.FitsCert (P)
open ReturnChoice.Source (EligiblePaid eligiblePaid_iff_of_schedule offerCarryOf offerCarryOf_congr)

variable (t : Member F T a D R) (i j : Half)

theorem directOffMask (g : Hash) :
    let G := (directPlan hb Q sites d).gate t i j
    (∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = ordinaryHash t q) →
      TopReplay.Scheduled t.val.2.1.1 (ordinaryHash t) g ∧
      ∀ q, DirectGate.Direct q → g q = ordinaryHash t q := by
  intro G off
  let rs := directRows d hb
  let H : Hash := fun q => if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q
  have keep : Keeps G D H := fun q _ nq => if_neg nq
  have att : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t) (key i j) G :=
    attached (prepare (compiled rs Q)) sites t i j
  have transfer (q : Query) (mem : q ∈ D) (eq : H q = ordinaryHash t q) :
      g q = ordinaryHash t q := by
    by_cases hit : q ∈ freeP G.fams G.Δ G.sk
    · exact (show H q = g q from if_pos hit).symm.trans eq
    · exact off q mem hit
  have sch : TopReplay.Scheduled t.val.2.1.1 (ordinaryHash t) H :=
    TopReplay.scheduled att keep hb rfl
  constructor
  · intro q mem k ck
    exact transfer q (hb (UpperWalk.bank (UpperWalk.step ck))) (sch q mem k ck)
  · intro q dir
    exact transfer q (hb (Bank.included dir.1))
      (DirectGate.read att keep hb (directFixed d hb Q t) dir)

theorem overlayCarry (z : Tables D) :
    let raw := t.val.2.1.1
    let mask := (directPlan hb Q sites d).mask i j D t
    let g := extend D ∅ (overlay mask (MemberTab.tab t) z)
    (∀ x : Paid, EligiblePaid raw (ordinaryHash t) x ↔ EligiblePaid raw g x) ∧
    (∀ p : P, (offerInputs input f).higher t p ↔
      ∃ x : Paid, x.p = p ∧ EligiblePaid raw g x) ∧
    (∀ p : P, offerCarry t p = offerCarryOf raw g p) := by
  intro raw mask g
  have off (q : Query) (mem : q ∈ D) (h : ¬ mask ⟨q,mem⟩) :
      g q = ordinaryHash t q := by
    simp only [g,ordinaryHash,extend,dif_pos mem,overlay,if_neg h]
  obtain ⟨sch,dir⟩ := directOffMask d hb Q sites t i j g (fun q m => off q m)
  have iffAt := eligiblePaid_iff_of_schedule sch dir
  refine ⟨iffAt,?_,offerCarryOf_congr sch dir⟩
  intro p
  change (∃ x : Paid, x.p = p ∧ EligiblePaid raw (ordinaryHash t) x) ↔ _
  exact exists_congr fun x => and_congr_right fun _ => iffAt x

#print axioms directOffMask
#print axioms overlayCarry
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
