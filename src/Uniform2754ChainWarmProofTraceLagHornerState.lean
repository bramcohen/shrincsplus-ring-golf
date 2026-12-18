import Uniform2754ChainWarmProofTraceLagHornerFlags
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

def triple (A B U V W S T : R) (rich : Bool) (u c m : ℕ) :=
  ((if rich then W+A*T else U+A)+4*B)^m *
    (((if rich then V+A*S else U+A)+2*B)^c * (U+A+B)^u)

def turn (A B U V W : R) (rich : Bool) (g G t u c m : ℕ) :=
  flagged g G t fun a b => coldCost A B U V W rich a b u c m

theorem turn_bound (A B U V W S T : R) (rich : Bool) (g G t u c m : ℕ)
    (hg : G ≤ g) (hG : G ≤ 1) (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (turn A B U V W rich g G t u c m)
      (select (V+2*A) (W+4*A) g G t * triple A B U V W S T rich u c m) := by
  rw [turn,←flagged_sum _ _ _ _ _ _ hg hG]
  apply mono hg
  intro a b h
  refine trans (cold_bound A B U V W S T rich a b u c m h wh sh) ?_
  exact ⟨0,by unfold triple; ring⟩

def state (A B U V W Y Z : R) (rich : Bool) (i F h g G t u c m : ℕ) :=
  flagged i F h fun r f => Z^f*Y^(r-f) * turn A B U V W rich g G t u c m

theorem state_bound (A B U V W Y Z S T : R) (rich : Bool) (i F h g G t u c m : ℕ)
    (hi : F ≤ i) (hF : F ≤ 1) (hg : G ≤ g) (hG : G ≤ 1)
    (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (state A B U V W Y Z rich i F h g G t u c m)
      (select Y Z i F h * (select (V+2*A) (W+4*A) g G t * triple A B U V W S T rich u c m)) := by
  rw [state,flagged_sum _ _ _ _ _ _ hi hF]
  exact mulLeft (turn_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hG wh sh) _

#print axioms state_bound
