import Uniform2752ReaderClock
import Uniform2752ReaderSuffix

/-! After four asks the service memory and balance are exactly initial.
Neither a mark nor a saved credit is carried over to the suffix. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (Programs)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Channel ReaderService
attribute [local irreducible] frame

namespace ServiceTag
variable {q : ℕ} (s : ServiceTag q)

def Calm : Prop := ∀ d c (i : Fin q), i.val < 4 → ∀ m e,
  let u := s.policy.choose m e (s.launches d c i)
  (¬ u.mark (d i)) ∧ u.next (d i) = s.policy.initMem ∧ u.rate.k = 1

theorem silent (h : s.Calm) (d : Tape q) (c : CoreState) (i : Fin q) (hi : i.val < 4) :
    ¬(s.tick d c i).mark (d i) := by
  let m := Suffix.state s.policy d (s.launches d c) i.val
  exact (h d c i hi m.1 m.2).1

theorem reset (h : s.Calm) (hq : 4 ≤ q) (d : Tape q) (c : CoreState) :
    Suffix.state s.policy d (s.launches d c) 4 = (s.policy.initMem,0) := by
  refine Suffix.state_four s.policy d _ hq ?_
  intro i hi
  have e := (h d c i hi s.policy.initMem 0).2
  exact Prod.ext e.1 (congrArg (fun k => 0+1-k) e.2)

theorem tick_suffix (h : s.Calm) (hq : 4 ≤ q) (d : Tape q) (c : CoreState) (i : Fin (q-4)) :
    s.tick d c (Suffix.idx i) =
      traceChoices s.policy (q-4) (Suffix.tailTape d) (Suffix.tailView (s.launches d c))
        s.policy.initMem 0 i :=
  Suffix.choice_tail _ _ _ (s.reset h hq d c) i

variable {sz : ShrincsGolf.Sizes} {I : Type} {j : ShrincsGolf.Query}

private theorem quiet_price (hj : frame j = none) (x : I × Coord → Uniform2754.Menu.Label)
    (cls : Classifier sz I) (d : Tape q) (snaps : Fin q → Snapshot sz I) (i : Fin q)
    {k : BitVec 256 → Raw sz Bool} {es : History sz} {rel : I × Coord → Bool}
    (h : snaps i = some ((Raw.ask j k, es), rel)) (m : Unit) (e : ℕ) :
    let u := (ReaderService.policy x j cls).choose m e (snaps i)
    (¬ u.mark (d i)) ∧ u.next (d i) = () ∧ u.rate.k = 1 := by
  have choose : (ReaderService.policy x j cls).choose = fun _ => ReaderService.act j cls := rfl
  have a : ReaderService.act j cls e (some ((Raw.ask j k, es), rel)) =
      ReaderService.blank 6 := by
    rw [ReaderService.act, hj]
    simp
  simp only [choose, h, a]
  exact ⟨fun z => z, True.intro, rfl⟩

theorem clocked_calm (hj : frame j = none) (x : I × Coord → Uniform2754.Menu.Label)
    (cls : Classifier sz I) (t : Raw sz Bool) (safe : ∀ L, permitted q L → t.Safe L)
    (base : Channel sz (I × Coord))
    (rule : History sz → ShrincsGolf.Query → Uniform2754.Compiler.View (I × Coord) →
      Option (BitVec 256)) : (clocked j x cls t safe base rule).Calm := by
  intro d c i hi m e
  let s := clocked j x cls t safe base rule
  have seen : ∃ k es rel, s.launches d c i = some ((Raw.ask j k, es), rel) := by
    rcases i with ⟨i, lt⟩
    change i < 4 at hi
    interval_cases i <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨k, es, rel, eq⟩ := seen
  exact quiet_price hj x cls d (s.launches d c) i eq m e

end ServiceTag

namespace PhysicalTag
variable {q : ℕ} {sz : ShrincsGolf.Sizes} {I : Type} (a : PhysicalTag sz I)
    (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)

theorem calm : (a.tag pg adv q).Calm :=
  ServiceTag.clocked_calm padding_unframed a.x a.cls _ (a.safe pg adv q)
    a.panel.base a.panel.partialAnswer

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
