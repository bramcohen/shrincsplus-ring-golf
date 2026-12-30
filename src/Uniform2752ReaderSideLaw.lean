import Uniform2752ReaderInputLaw
import Uniform2752CoupledQuarter
import Uniform2752CoupledUpper

/-! The quarter and upper input tests use the submitted operand.
The observer for the quarter case follows the first unavailable side.
In the start case it suffices to know that the field encoding is injective. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeter Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Answer)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable {W : Type} {sz : Sizes}

def offered (r : Ring) (right : Bool) := if right then r.y else r.x

def zeroAt (Q : QData) (r : Ring) (right : Bool) :=
  Q.Z (if right then (Q.zeros r).2 else (Q.zeros r).1)

theorem quarter_side (Q : QData) (avail : History sz → Loc → Bool)
    (es : History sz) (r : Ring) (h : Q.Hit avail es r) :
    offered r (avail es (Q.zeros r).1) = zeroAt Q r (avail es (Q.zeros r).1) := by
  rcases h with ⟨a,e⟩ | ⟨a,_,e⟩ <;> simp [offered, zeroAt, a, e]

theorem quarter_law (s : Finset W) (event : W → Prop)
    (Q : W → QData) (avail : W → History sz → Loc → Bool) (es : W → History sz)
    (r : W → Ring) (obs : W → Answer) (law : UniformOn s obs) (y : Lab)
    (cover : ∀ w ∈ s, event w →
      let side := avail w (es w) ((Q w).zeros (r w)).1
      (Q w).Hit (avail w) (es w) (r w) ∧ offered (r w) side = y ∧
        zeroAt (Q w) (r w) side = Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label (obs w))) :
    InputLaw s event Uniform2754.Menu.m := by
  refine InputLaw.word (.ordinary y.val) obs law ?_
  intro w hw e
  obtain ⟨h,a,z⟩ := cover w hw e
  have eq := quarter_side (Q w) (avail w) (es w) (r w) h
  exact congrArg Fin.val (z.symm.trans (eq.symm.trans a))

variable (s : Finset W) (event : W → Prop) (U : W → UData sz)
    (es : W → History sz) (r : W → Query)

theorem interior_law (obs : W → Answer) (law : UniformOn s obs) (y : Lab)
    (cover : ∀ w ∈ s, event w →
      (U w).Hit (es w) (r w) ∧ (U w).liveOp (r w) = y ∧
        (U w).liveLab (r w) = Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label (obs w))) :
    InputLaw s event rateC := by
  refine InputLaw.word (.interior y.val) obs law ?_
  intro w hw e
  obtain ⟨h,a,z⟩ := cover w hw e
  exact congrArg Fin.val (z.symm.trans (h.2.2.symm.trans a))

theorem field_law (obs : W → FieldValue) (law : UniformOn s obs)
    (code : FieldValue → Lab) (inj : Function.Injective code) (y : Lab)
    (cover : ∀ w ∈ s, event w →
      (U w).Hit (es w) (r w) ∧ (U w).liveOp (r w) = y ∧
        (U w).liveLab (r w) = code (obs w)) :
    InputLaw s event rateP0 := by
  have eq (w : W) (hw : w ∈ s) (e : event w) : code (obs w) = y := by
    obtain ⟨h,a,z⟩ := cover w hw e
    exact z.symm.trans (h.2.2.symm.trans a)
  by_cases h : ∃ w ∈ s, event w
  · obtain ⟨w,hw,e⟩ := h
    exact .start (obs w) obs law fun v hv a => inj ((eq v hv a).trans (eq w hw e).symm)
  · exact .start ⟨0,by decide +kernel⟩ obs law fun v hv a => False.elim (h ⟨v,hv,a⟩)

end
end Uniform2754.Compiler.Tape.ReaderService.Account
