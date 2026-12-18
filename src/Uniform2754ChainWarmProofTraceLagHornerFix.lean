import Uniform2754ChainWarmProofTraceLagHornerSlice
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

theorem fixedFlag {g G t : ℕ} (hg : G≤g) (r : R) {f h : ℕ → ℕ → R}
    (h₀ : ∀ a b, b≤a → Below (r*f a b) (h a b)) :
    Below (r*flagged g G t f) (flagged g G t h) := by
  have e : r*flagged g G t f = flagged g G t (fun a b => r*f a b) := by
    simp only [flagged,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> ring
  rw [e]
  exact mono hg h₀

def fixedLate (U V W : R) (rich : Bool) (a g G u c m : ℕ) :=
  filtered G (g-G) (u+c+m) a fun z w j =>
    cost U V W rich (g-(z+w)) (G-z) u c m j

def fixedEarly (U V W : R) (rich : Bool) (b a g G u c m : ℕ) :=
  filtered m c u b fun z w j =>
    fixedLate U V W rich a g G (u-j) (c-w) (m-z)

def fixedState (U V W Y Z : R) (rich : Bool) (b a i F h g G t u c m : ℕ) :=
  flagged i F h fun r f =>
    Z^f*Y^(r-f) * flagged g G t fun g G => fixedEarly U V W rich b a g G u c m

theorem fixed_late (A U V W : R) (rich : Bool) (a g G u c m : ℕ) :
    Below (A^a*fixedLate U V W rich a g G u c m) (ordinaryCost A U V W rich g G u c m) := by
  rw [←mul_one (A^a)]
  unfold fixedLate ordinaryCost
  apply filtered_bound
  intro z hz w hw j hj
  rw [one_mul]
  exact refl _

theorem fixed_early (A B U V W : R) (rich : Bool) (b a g G u c m : ℕ) :
    Below ((B^b*A^a)*fixedEarly U V W rich b a g G u c m) (coldCost A B U V W rich g G u c m) := by
  unfold fixedEarly coldCost
  apply filtered_bound
  intro z hz w hw j hj
  exact fixed_late _ _ _ _ _ _ _ _ _ _ _

theorem fixed_state (A B U V W Y Z : R) (rich : Bool) (b a i F h g G t u c m : ℕ)
    (hi : F ≤ i) (hg : G ≤ g) :
    Below ((B^b*A^a)*fixedState U V W Y Z rich b a i F h g G t u c m)
      (state A B U V W Y Z rich i F h g G t u c m) := by
  unfold fixedState state turn
  apply fixedFlag hi
  intro r f _
  rw [mul_left_comm]
  apply mulLeft
  apply fixedFlag hg
  intro j k _
  exact fixed_early _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms fixed_state
