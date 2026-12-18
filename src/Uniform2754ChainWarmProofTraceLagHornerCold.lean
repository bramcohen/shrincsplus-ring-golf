import Uniform2754ChainWarmProofTraceLagHornerOrdinary
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

def coldCost (A B U V W : R) (rich : Bool) (g G u c m : ℕ) :=
  choices m (4*B) fun z =>
    choices c (2*B) fun w =>
      choices u B fun i =>
        ordinaryCost A U V W rich g G (u-i) (c-w) (m-z)

theorem cold_bound (A B U V W S T : R) (rich : Bool) (g G u c m : ℕ) (hg : G≤g)
    (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (coldCost A B U V W rich g G u c m)
      (((if rich then W+A*T else U+A)+4*B)^m *
        (((if rich then V+A*S else U+A)+2*B)^c *
          ((U+A+B)^u * ((W+4*A)^G * (V+2*A)^(g-G))))) := by
  unfold coldCost
  rw [←choosePow]
  apply each
  intro z _
  rw [mul_left_comm _ (((if rich then V+A*S else U+A)+2*B)^c),←choosePow]
  apply each
  intro w _
  rw [←mul_assoc _ _ ((U+A+B)^u * _),mul_left_comm _ ((U+A+B)^u),←choosePow]
  apply each
  intro i _
  refine trans (ordinary_bound A U V W S T rich g G (u-i) (c-w) (m-z) hg wh sh) ?_
  exact ⟨0,by unfold remainder;ring⟩

#print axioms cold_bound
