import Uniform2752NonceVisibleTests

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

variable (C : I → Copy sz B n) (fib : B → FibTab)
    (bids : B → List (Entry sz) → Query → Bid)

theorem sufficient (h : Tests C fib) : Realizable C fib bids := by
  have hs := fun b E m l => (unique_iff _ none).mp (h.signs b E m l)
  have hw := fun b E q => (compatible_iff _).mp (h.words b E q)
  have hp := fun b => (unique_iff _ (0 : Wd)).mp (h.pads b)
  let p : B → Desk sz := fun b =>
    { back := Classical.choose (hp b)
      selector := fib b
      payload := fun E m l => Classical.choose (hs b E m l)
      partialWord := fun E q => Classical.choose (hw b E q)
      bid := bids b }
  refine ⟨p, fun _ => rfl, fun _ => rfl, ?_⟩
  intro i
  let b := (C i).tag
  constructor
  · intro es m hit
    rw [(C i).sign_eq]
    exact Classical.choose_spec (hs b ((C i).entries es) m ((C i).lookup m)) _
      ⟨i,es,hit,rfl,rfl,rfl,rfl⟩
  · intro es q hit
    cases fr : frame q with
    | some l =>
      rw [(C i).frame_eq _ _ _ fr]
      exact h.frames i es q l hit fr
    | none =>
      by_cases pad : q = padding
      · subst q
        rw [(C i).pad_eq]
        exact Classical.choose_spec (hp b) _ ⟨i,es,hit,rfl,rfl⟩
      · rw [(C i).word_eq _ _ _ fr pad]
        exact Classical.choose_spec (hw b ((C i).entries es) q) _ _
          ⟨fr,pad,i,es,hit,rfl,rfl,rfl,rfl⟩

theorem realizable_iff : Realizable C fib bids ↔ Tests C fib :=
  ⟨necessary C fib bids, sufficient C fib bids⟩

#print axioms sufficient
#print axioms realizable_iff

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
