import Uniform2752CoupledGate

/-! Entry 69 (census 9.2.2): extensional equality of gateOther from equal families and background.
See docs/reduction/VisibleAnswer2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem Ready2752.GateOther.checked
    {sz : Sizes} {K : Type} {m : ℕ} {F G : Fin m → Family sz K}
    {b c : Query → BitVec 256} (fam : F = G) (bg : b = c) :
    gateOther F b = gateOther G c := by
  subst fam
  subst bg
  rfl

#print axioms Ready2752.GateOther.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
