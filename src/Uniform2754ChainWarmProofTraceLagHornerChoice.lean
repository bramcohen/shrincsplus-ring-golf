import Uniform2754ChainWarmProofTraceLagHornerTotal
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

def Below (x y : R) : Prop := ∃ z, y=x+z

theorem refl (x : R) : Below x x := ⟨0,by simp⟩
theorem trans {x y z : R} (h : Below x y) (g : Below y z) : Below x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,add_assoc _ _ _⟩

theorem left (x y : R) : Below x (x+y) := ⟨y,rfl⟩

theorem add {x y a b : R} (h : Below x y) (g : Below a b) : Below (x+a) (y+b) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨r+s,by ring⟩

theorem mul {x y : R} (h : Below x y) (z : R) : Below (x*z) (y*z) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r*z,by ring⟩

theorem mulLeft {x y : R} (h : Below x y) (z : R) : Below (z*x) (z*y) := by
  rw [mul_comm z x,mul_comm z y]
  exact mul h z

theorem sum {I : Type} {S : Finset I} {f g : I → R} (h : ∀ i ∈ S, Below (f i) (g i)) :
    Below (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  unfold Below at h
  choose! r hr using h
  exact ⟨∑ i ∈ S, r i, by rw [←sum_add_distrib];exact sum_congr rfl hr⟩

theorem coeff {P Q : ℕ[X]} (h : Below P Q) (p : ℕ) : P.coeff p ≤ Q.coeff p := by
  obtain ⟨r,rfl⟩ := h
  simp

def choices (n : ℕ) (A : R) (f : ℕ → R) :=
  ∑ i ∈ range (n+1), (n.choose i:R)*A^i*f i

theorem split (n : ℕ) (A : R) (f : ℕ → R) :
    choices (n+1) A f = choices n A f + choices n A (fun i => A*f (i+1)) := by
  have keep : choices n A f =
      f 0 + ∑ i ∈ range (n+1), (n.choose (i+1):R)*A^(i+1)*f (i+1) := by
    have h : choices n A f = ∑ i ∈ range (n+1+1), (n.choose i:R)*A^i*f i := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (show n<n+1 by omega)]
      simp [choices]
    rw [h,sum_range_succ']
    simp [add_comm]
  rw [keep,choices,choices,sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
  rw [add_assoc (f 0),←sum_add_distrib,add_comm _ (f 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

theorem grow (n : ℕ) (A keep take : R) (f g : ℕ → R)
    (stay : ∀ i ≤ n, g i = f i*keep)
    (use : ∀ i ≤ n, Below (g (i+1)) (f i*take)) :
    Below (choices (n+1) A g) (choices n A f * (keep+A*take)) := by
  rw [split,mul_add,choices,choices,choices,sum_mul,sum_mul]
  apply add
  · apply sum
    intro i hi
    rw [stay i (by simpa using hi)]
    exact ⟨0,by ring⟩
  · apply sum
    intro i hi
    rw [show (n.choose i:R)*A^i*f i*(A*take) = (n.choose i:R)*A^i*(A*(f i*take)) by ring]
    exact mulLeft (mulLeft (use i (by simpa using hi)) A) _

#print axioms grow
