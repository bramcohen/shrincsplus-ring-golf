import Uniform2754ChainWarmProofTraceLagHornerComplete
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

theorem each {n : ℕ} {A : R} {f g : ℕ → R} (h : ∀ i ≤ n, Below (f i) (g i)) :
    Below (choices n A f) (choices n A g) := by
  apply sum
  intro i hi
  exact mulLeft (h i (by simpa using hi)) _

theorem choosePow (n : ℕ) (A B r : R) :
    choices n A (fun i => B^(n-i)*r) = (B+A)^n*r := by
  rw [choices,add_comm B A,add_pow,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

def ordinaryCost (A U V W : R) (rich : Bool) (g G u c m : ℕ) :=
  choices G (4*A) fun z =>
    choices (g-G) (2*A) fun w =>
      choices (u+c+m) A (cost U V W rich (g-(z+w)) (G-z) u c m)

def remainder (A U V W S T : R) (rich : Bool) (u c m : ℕ) :=
    (U+A)^u*(if rich then V+A*S else U+A)^c*(if rich then W+A*T else U+A)^m

theorem ordinary_bound (A U V W S T : R) (rich : Bool) (g G u c m : ℕ) (hg : G≤g)
    (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (ordinaryCost A U V W rich g G u c m)
      ((W+4*A)^G*((V+2*A)^(g-G)*remainder A U V W S T rich u c m)) := by
  rw [ordinaryCost,←choosePow]
  apply each
  intro z hz
  rw [mul_left_comm (W^(G-z)) ((V+2*A)^(g-G)),←choosePow]
  apply each
  intro w hw
  refine trans (estimate A U V W S T rich (g-(z+w)) (G-z) u c m (by omega) wh sh) ?_
  rw [show g-(z+w)-(G-z)=g-G-w by omega]
  exact ⟨0,by unfold remainder;ring⟩

#print axioms ordinary_bound
