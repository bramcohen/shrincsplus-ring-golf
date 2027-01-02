import Uniform2752NonceRequestPaths

/-! Presecret examination includes the genuine packets of the present quarters.
See NonceCount2752.md. -/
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

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (input : Member F T a D R → MenuSource)
variable [MemberTab (Member F T a D R) D]

open Uniform2754.Calls.Wire (Ring)

def quarterExam (t : Member F T a D R) (r : Ring) : Prop :=
  let L := initialVector input t
  let g := extend D ∅ (MemberTab.tab t)
  ∃ (p : P), L.reads.requests.cache.active p ∧
    ∃ (yes : L.success p) (o : Count.Owner p) (u : Fin 6) (h : 2 ≤ u.val) (i : Count.Rank p u),
      yes.choose.2.2.present o u i ∧
      r = packets p (ordinaryZeros (input t).row.seed g p) (Count.cell o h i)

def examinedInput (t : Member F T a D R) : MenuSource :=
  let m := input t
  {m with row := {m.row with input := {m.row.input with
    examined := fun r => m.row.input.examined r ∨ quarterExam input t r}}}

def examinedReads (t : Member F T a D R) : VectorReads (initialVector (examinedInput input) t) :=
  (initialVector input t).reads

def examinedSource := readSource (examinedInput input) (examinedReads input)

theorem examinedVisits (hb : Bank.book ⊆ D) (Q : ℕ) :
    LiveVisits (sourceRows (examinedSource input) hb) Q := by
  intro t p active yes o u i mem
  let rows := sourceRows (examinedSource input) hb
  let g := extend D ∅ (MemberTab.tab t)
  let d := (compiled rows Q t).menu
  let L := initialVector input t
  let cells := packets p (ordinaryZeros (input t).row.seed g p)
  have act : L.reads.requests.cache.active p := active
  have ok : L.success p := yes
  have cover : Count.QuarterCoverage ok (fun j => d.examined (cells j)) := by
    intro a b h j hj
    exact Or.inr ⟨p,act,ok,a,b,h,j,hj,rfl⟩
  exact Count.rankMembers (H := fun r => g (ringQuery r))
    (v := fun j => g (ringQuery (cells j))) (g := g) (m := d) (L := L) (o := o)
    rfl act active ok rfl cover i mem

#print axioms examinedVisits
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
