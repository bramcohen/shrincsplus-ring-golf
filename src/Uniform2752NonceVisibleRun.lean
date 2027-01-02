import Uniform2752NonceVisibleDesk

/-! NonceVisibleDesk2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] frame

open Channel Channel.Live
namespace VisibleDesk
variable {sz : Sizes} {B I : Type} {n : ℕ}

namespace Copy
variable (c : Copy sz B n) (p : Desk sz)

theorem view_eq (v : View (Empty × Coord)) : v = emptyView := by
  funext i
  exact i.1.elim

/-- A service on the same tree replays the path if it agrees at reached signs and fresh asks. -/
theorem run_eq_of_replies (target : Service sz (Empty × Coord)) (stop : ℕ)
    (sign : ∀ i < stop, ∀ m k es rel, c.path i = ((Raw.sign m k, es), rel) →
      target.sign es m emptyView = c.payload es m)
    (fresh : ∀ i < stop, ∀ q k es rel, c.path i = ((Raw.ask q k, es), rel) → cached q es = none →
      target.answer es q emptyView = c.answer es q) :
    ∀ j ≤ stop, Run target c.tree Desk.labels j = c.path j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ i ih =>
    intro le
    have lt : i < stop := le
    change (target.machine c.tree).step Desk.labels
        (Run target c.tree Desk.labels i) =
      (c.source.machine c.tree).step Desk.labels (c.path i)
    rw [ih (Nat.le_of_lt lt)]
    generalize hz : c.path i = z
    have merge : (target.machine c.tree).merge z =
        (c.source.machine c.tree).merge z := by
      funext u
      exact u.1.elim
    change (target.next z.1
        (PublicRun.visible Desk.labels ((target.machine c.tree).merge z)),
        (target.machine c.tree).merge z) =
      (c.source.next z.1 (PublicRun.visible Desk.labels ((c.source.machine c.tree).merge z)),
        (c.source.machine c.tree).merge z)
    rw [merge, view_eq]
    apply congrArg (fun x => (x, (c.source.machine c.tree).merge z))
    obtain ⟨⟨r,es⟩,rel⟩ := z
    cases r with
    | done a => rfl
    | sign m k =>
      have hs := sign i lt m k es rel hz
      simp only [Service.next, hs, payload]
    | ask q k =>
      cases hit : cached q es with
      | some w => simp only [Service.next, hit, Option.getD_some]
      | none =>
        have hw := fresh i lt q k es rel hz hit
        simp only [Service.next, hw, answer]

theorem run_eq_on (h : c.Matches p) :
    ∀ j ≤ n, Run (c.target p) c.tree Desk.labels j = c.path j := by
  refine c.run_eq_of_replies (c.target p) n ?_ ?_
  · intro i hi m k es rel run
    exact h.sign es m ⟨i, hi, k, rel, run⟩
  · intro i hi q k es rel run miss
    exact h.fresh es q ⟨miss, i, hi, k, rel, run⟩

#print axioms view_eq
#print axioms run_eq_of_replies
#print axioms run_eq_on
end Copy

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
