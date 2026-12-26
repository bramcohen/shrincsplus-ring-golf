import Uniform2754TransportBottomDriverOuterServicePrice
import Uniform2754TransportBottomDriverParse
import Uniform2754TransportBottomDriverOuterServiceFamily

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M4a of the comparison build plan (A38), lane IA: the zero-price lemma. If every layout classifies the parse of the request of step `i` of the common run as `none`
(for every excluded set and released set), then `Services.price c ss d b U i = 0`.
Statement: `price_zero_of_classify_none (c ss d b U i) (h : ∀ p E rel, (physicalLayout (ss p).m p).classify E rel (RequestView.parse (request (Run.state (commonRun c ss d (fun _ => U)) i))) = none) : price c ss d b U i = 0`.
Adapted from the proposal of A38 M4 (1); changes: the request is `Uniform2754.Compiler.request` (the proposal wrote `Live.request`, which is not a declaration), `Run.state` is `Outer.Joint.Run.state`; the new helper
`Run.Meets.request_eq` is the inner induction `same` of `Run.shared` (OuterPositionCommon), which is not exported there, stated on the requests (the two states have types `Session u.sz`, `Session v.sz`, equal only after destructuring `Meets`); `live_false` is the fact that a live action needs `firstOperand` to be `some`.
Proof: `Adaptive.price` is an `if` on `exists p, debit`; a debit gives a probe, i.e. `Action.live` of the machine action at step `i`; its view is `(released, request of the machine state i)`; `Services.supplied` says the machine
runs `Meets` the common run, so the states agree up to `n` (`request_eq`); `Layout.firstOperand` is `classify` of the parse. Status of the inputs: the hypothesis `h` is on the data (status (c): it is a property of the
layouts of the services, to be given where `ExtEngine` is built). Joint satisfiability: the hypothesis holds when the request of step `i` is `2^512` (`RequestView.parse (2^512)` is classified `none`, `Region.silent`).
-/
set_option autoImplicit false

namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint

theorem Run.Meets.request_eq {u v : Run} {n : ℕ} (h : Run.Meets u v n) (i : ℕ) (hi : i ≤ n) :
    request (u.state i) = request (v.state i) := by
  obtain ⟨sz, D, H, a, b, t, x, y, rfl, rfl, ok⟩ := h
  have same : ∀ j : ℕ, j ≤ n →
      (Run.mk sz D a t x).state j = (Run.mk sz H b t y).state j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      rw [Run.next, Run.next, ← prev]
      exact Run.next_eq _ _ _ _ _ (ok j (by omega) prev)
  rw [same i hi]

theorem live_false {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (E : K × Coord → Finset Label)
    (act : Action (K × Coord)) (x : K × Coord → Label) (hl : Action.live w E act x) (m : ℕ)
    (hv : (act.view x).2 = m) (hn : ∀ E' rel, w.firstOperand E' rel m = none) : False := by
  unfold Action.live at hl
  rw [hv, hn] at hl
  exact absurd hl (by simp)

namespace Services

theorem price_zero_of_classify_none {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (b U : Table) (i : Fin n)
    (h : ∀ p E rel, (physicalLayout (ss p).m p).classify E rel
      (RequestView.parse (request (Run.state (commonRun c ss d (fun _ => U)) i))) = none) :
    Services.price c ss d b U i = 0 := by
  unfold Services.price Adaptive.price
  rw [if_neg]
  rintro ⟨p, _, a, hprobe⟩
  obtain ⟨y, hy, hlive, _⟩ := hprobe
  have meets := supplied c ss d (fun _ => U) b p y hy
  have e := meets.request_eq i i.isLt.le
  refine live_false _ _ _ _ hlive (request (Run.state (commonRun c ss d (fun _ => U)) i)) ?_ ?_
  · exact e
  · intro E rel
    exact h p E rel

#print axioms price_zero_of_classify_none
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
