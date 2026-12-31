import Uniform2752DescentPrefix
import Uniform2752PlayerPathKeepG

/-! Assembly of the descent (PlayerDescent2752.md): `DescentK` from the local steps.

* `Event.Steps k a x`: the data of the descent along the ticket `x` at the helpers `a`.  It holds
  the caps `A`, the active cuts `At` with `At 45 = 13 + c`, the identification predicate `Id`, and
  the four local steps (`mateStep`, `actStep`, `pairStep`, `start`) with `Mem` the helper closure.
* `Event.covered_of_Steps` and `Scan2754P.event_of_Steps`: such data give `Event.covered` and the
  digest event at the gathered helpers of the read place.
* `descentK_of_steps`: `DescentK` holds if, on a kept counted win with no genuine list hit, no
  earlier input event and full prefix agreement, the failure of the four exceptions
  (InactiveVerify, UpperFail, InputEv, OutputHit) supplies `Steps` at the tier, the gathered
  helpers and the ticket of `read P y`.

The named input left is that implication (`StepsOff`).  It carries PlayerDescent's three
interfaces and the four LocalStep cases: the verification trace gives `P, xs, y`, upper
identification holds off UpperFail, and the tape and service are synchronized off InputEv and
OutputHit.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)

/-- The descent data along `x` at the helpers `a`. -/
structure Steps {H : Type} (k : Fin 3) (a : H → Ticket) (x : Ticket) where
  A : ℕ → ℕ
  At : ℕ → ℕ
  Id : ℕ → Site → ℕ → Prop
  hAt : At 45 = 13 + (last x).c
  mateStep : ∀ j ≤ 45, ∀ e < cutDeg x j, Id j (Sibling (path k x) j) e →
    Id j (Sibling (path k x) j) (e+1) ∧ Mem k a A j (Sibling (path k x) j) (e+1)
  actStep : ∀ j ≤ 45, ∀ e < At j, Id j ((path k x).site (j+1)) e →
    Id j ((path k x).site (j+1)) (e+1) ∧ Mem k a A j ((path k x).site (j+1)) (e+1)
  pairStep : ∀ j < 45, Id j ((path k x).site (j+1)) (At j) →
    ∀ b, Id (j+1) (step ((path k x).site (j+1)) b) 0 ∧
      Mem k a A (j+1) (step ((path k x).site (j+1)) b) 0
  start : Id 0 ((path k x).site 1) 0 ∧ Id 0 (Sibling (path k x) 0) 0

theorem covered_of_Steps {H : Type} (k : Fin 3) (a : H → Ticket) (x : Ticket) (S : Steps k a x) :
    covered k a x :=
  covered_of_steps k a x S.A S.At S.Id S.hAt S.mateStep S.actStep S.pairStep S.start

end Short2755.Primary.RootGame.Alias29.Event

namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open _root_.Alias29.U2754.Digest (Answer Ticket Place)

/-- The descent data at the read place of `y`, with the helpers gathered from `xs`. -/
abbrev StepsAt (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer) :=
  Short2755.Primary.RootGame.Alias29.Event.Steps (Census.tier (Draw2754P.read P y).1)
    (fun i : ↥(gathered P xs (Draw2754P.read P y).1) => i.val) (Draw2754P.read P y).2

theorem event_of_Steps (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer)
    (S : StepsAt P xs y) : event P xs y :=
  event_of_covered P xs y (Short2755.Primary.RootGame.Alias29.Event.covered_of_Steps _ _ _ S)

end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)




variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

/-- **Named input** (PlayerDescent2752.md: the three interfaces and the four local steps).  On a
kept counted win with no genuine list hit, no earlier input event and full prefix agreement,
if none of the four exceptions holds, the descent data exist at the digest arguments. -/
def StepsOff (w : RunState sz (K × Coord) → ℚ) (Keep : Prop) (InputEvent : ℕ → Prop)
    (IGenP InactiveVerify UpperFail InputEv OutputHit : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List _root_.Alias29.U2754.Digest.Answer)
    (y : _root_.Alias29.U2754.Digest.Answer) (n : ℕ) : Prop :=
  Keep → 0 < w (real pg sk h p t n) → ¬ IGenP → (¬ ∃ j < n, InputEvent j) →
    (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
    ¬ InactiveVerify → ¬ UpperFail → ¬ InputEv → ¬ OutputHit →
    Nonempty (Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.StepsAt P xs y)

theorem descentK_of_steps (w : RunState sz (K × Coord) → ℚ) (Keep : Prop) (InputEvent : ℕ → Prop)
    (IGenP InactiveVerify UpperFail InputEv OutputHit : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List _root_.Alias29.U2754.Digest.Answer)
    (y : _root_.Alias29.U2754.Digest.Answer) (n : ℕ)
    (so : StepsOff pg sk h p t x w Keep InputEvent IGenP InactiveVerify UpperFail InputEv OutputHit
      P xs y n) :
    DescentK pg sk h p t x w Keep InputEvent IGenP InactiveVerify UpperFail InputEv OutputHit
      P xs y n := by
  intro kp pos ig ie ag
  by_cases a1 : InactiveVerify
  · exact .inl a1
  by_cases a2 : UpperFail
  · exact .inr (.inl a2)
  by_cases a3 : InputEv
  · exact .inr (.inr (.inl a3))
  by_cases a4 : OutputHit
  · exact .inr (.inr (.inr (.inl a4)))
  obtain ⟨S⟩ := so kp pos ig ie ag a1 a2 a3 a4
  exact .inr (.inr (.inr (.inr
    (Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event_of_Steps P xs y S))))

#print axioms descentK_of_steps
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
