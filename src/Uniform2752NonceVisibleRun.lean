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

/-- Two services on one tree agree through a prefix if the reached signs and fresh asks agree. -/
theorem service_run_eq_of_replies (source target : Service sz (Empty × Coord))
    (tree : Raw sz Bool) (stop : ℕ)
    (sign : ∀ i < stop, ∀ m k es rel, Run source tree Desk.labels i = ((Raw.sign m k, es), rel) →
      target.sign es m emptyView = source.sign es m emptyView)
    (fresh : ∀ i < stop, ∀ q k es rel,
      Run source tree Desk.labels i = ((Raw.ask q k, es), rel) → cached q es = none →
      target.answer es q emptyView = source.answer es q emptyView) :
    ∀ j ≤ stop, Run target tree Desk.labels j = Run source tree Desk.labels j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ i ih =>
    intro le
    have lt : i < stop := le
    change (target.machine tree).step Desk.labels (Run target tree Desk.labels i) =
      (source.machine tree).step Desk.labels (Run source tree Desk.labels i)
    rw [ih (Nat.le_of_lt lt)]
    generalize hz : Run source tree Desk.labels i = z
    have merge : (target.machine tree).merge z = (source.machine tree).merge z := by
      funext u
      exact u.1.elim
    change (target.next z.1
        (PublicRun.visible Desk.labels ((target.machine tree).merge z)),
        (target.machine tree).merge z) =
      (source.next z.1 (PublicRun.visible Desk.labels ((source.machine tree).merge z)),
        (source.machine tree).merge z)
    rw [merge, view_eq]
    apply congrArg (fun x => (x, (source.machine tree).merge z))
    obtain ⟨⟨r,es⟩,rel⟩ := z
    cases r with
    | done a => rfl
    | sign m k =>
      have hs := sign i lt m k es rel hz
      simp only [Service.next, hs]
    | ask q k =>
      cases hit : cached q es with
      | some w => simp only [Service.next, hit, Option.getD_some]
      | none =>
        have hw := fresh i lt q k es rel hz hit
        simp only [Service.next, hw]

/-- A service on the same tree replays the copy from agreement at reached replies. -/
theorem run_eq_of_replies (target : Service sz (Empty × Coord)) (stop : ℕ)
    (sign : ∀ i < stop, ∀ m k es rel, c.path i = ((Raw.sign m k, es), rel) →
      target.sign es m emptyView = c.payload es m)
    (fresh : ∀ i < stop, ∀ q k es rel, c.path i = ((Raw.ask q k, es), rel) → cached q es = none →
      target.answer es q emptyView = c.answer es q) :
    ∀ j ≤ stop, Run target c.tree Desk.labels j = c.path j :=
  service_run_eq_of_replies c.source target c.tree stop sign fresh

theorem run_eq_on (h : c.Matches p) :
    ∀ j ≤ n, Run (c.target p) c.tree Desk.labels j = c.path j := by
  refine c.run_eq_of_replies (c.target p) n ?_ ?_
  · intro i hi m k es rel run
    exact h.sign es m ⟨i, hi, k, rel, run⟩
  · intro i hi q k es rel run miss
    exact h.fresh es q ⟨miss, i, hi, k, rel, run⟩

#print axioms view_eq
#print axioms service_run_eq_of_replies
#print axioms run_eq_of_replies
#print axioms run_eq_on
end Copy

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
