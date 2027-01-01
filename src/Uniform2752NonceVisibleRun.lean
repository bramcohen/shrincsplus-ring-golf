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

theorem run_eq_on (h : c.Matches p) :
    ∀ j ≤ n, Run (c.target p) c.tree Desk.labels j = c.path j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ i ih =>
    intro le
    have lt : i < n := le
    change ((c.target p).machine c.tree).step Desk.labels
        (Run (c.target p) c.tree Desk.labels i) =
      (c.source.machine c.tree).step Desk.labels (c.path i)
    rw [ih (Nat.le_of_lt lt)]
    generalize hz : c.path i = z
    have merge : ((c.target p).machine c.tree).merge z =
        (c.source.machine c.tree).merge z := by
      funext u
      exact u.1.elim
    change ((c.target p).next z.1
        (PublicRun.visible Desk.labels (((c.target p).machine c.tree).merge z)),
        ((c.target p).machine c.tree).merge z) =
      (c.source.next z.1 (PublicRun.visible Desk.labels ((c.source.machine c.tree).merge z)),
        (c.source.machine c.tree).merge z)
    rw [merge, view_eq]
    apply congrArg (fun x => (x, (c.source.machine c.tree).merge z))
    obtain ⟨⟨r,es⟩,rel⟩ := z
    cases r with
    | done a => rfl
    | sign m k =>
      have hs := h.sign es m ⟨i,lt,k,rel,hz⟩
      simp only [Service.next, hs, payload]
    | ask q k =>
      cases hit : cached q es with
      | some w => simp only [Service.next, hit, Option.getD_some]
      | none =>
        have hw := h.fresh es q ⟨hit,i,lt,k,rel,hz⟩
        simp only [Service.next, hw, answer]

#print axioms view_eq
#print axioms run_eq_on
end Copy

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
