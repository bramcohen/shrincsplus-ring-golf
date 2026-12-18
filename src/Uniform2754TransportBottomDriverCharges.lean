import Uniform2754TransportBottomDriverCorrect
import Uniform2754TransportBottomDriverAdaptive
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

def get (f : ∀ y, z.actual T z.fuel y → ℚ) : ℚ :=
  if r : ∃ y, z.actual T z.fuel y then f _ r.choose_spec else 0

include h in
theorem get_eq (f : ∀ y, z.actual T z.fuel y → ℚ) : z.get T f = f out h := by
  have r : ∃ y, z.actual T z.fuel y := ⟨out,h⟩
  rw [get,dif_pos r]
  have eq := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst out
  rfl

def service : SetupAt z.m z.sz := fun e y E =>
  let c := z.setup e y E
  (taped c.1 (gate z.layout) d,c.2)

def input := z.get T fun y g =>
  capacity z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv n (z.service d) T y g
    (physicalDraw z.layout (z.menus T y g) (z.study T y g) T)

def expense := z.get T fun y g =>
  let a := z.menus T y g
  let u := z.study T y g
  let c := z.cfg T y g
  let draw := physicalDraw z.layout a u T
  let p := compile z.pg z.adv z.tp c.2
  Action.bill z.layout (z.layout.build a u).excluded
    (fun i : Fin n => action z.layout a u draw c.1 p (gate z.layout) d i.val)
    (original (z.layout.build a u))

def guesses := z.input d T - ((n : ℚ) * Menu.f - z.expense d T)

def outputs := z.get T fun y g =>
  let a := z.menus T y g
  let u := z.study T y g
  let c := z.cfg T y g
  let draw := physicalDraw z.layout a u T
  let p := compile z.pg z.adv z.tp c.2
  1 - survival z.layout a u draw c.1 p (gate z.layout) d n

def tests (draw : Layout.Output (Owner z.m) → Label → Extra) (i : Fin n) :=
  let c := z.cfg T out h
  action z.layout (z.menus T out h) (z.study T out h) draw c.1
    (compile z.pg z.adv z.tp c.2) (gate z.layout) d i.val

include h in
theorem guess_eq :
    let w := z.layout
    let a := z.menus T out h
    let u := z.study T out h
    let t := w.build a u
    z.guesses d T = Action.hits w t.excluded (dummy z.m)
      (z.tests d T out h (physicalDraw w a u T)) (original t) := by
  intro w a u t
  rw [guesses,input,expense,z.get_eq T out h,z.get_eq T out h]
  exact add_sub_cancel_right _ _

#print axioms guess_eq
end Config
end
end Uniform2754.Compiler.Tape
