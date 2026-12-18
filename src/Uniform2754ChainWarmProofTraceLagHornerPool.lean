import Uniform2754ChainWarmProofTraceLagHornerSelect

namespace WarmCore.Intake.Light.Lag.Horner.Choice.Pool
open Finset Polynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {R : Type} [CommSemiring R]

theorem both {a b c d : R} (h : Below a b) (k : Below c d) :
    Below (a*c) (b*d) :=
  trans (mul h c) (mulLeft k b)

theorem power {a b : R} (h : Below a b) (n : ℕ) : Below (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero];exact refl _
  | succ n ih => rw [pow_succ,pow_succ];exact both ih h

def cover (N H : ℕ) (B : R) := (1+4*B)^min N H * (1+2*B)^(N-min N H)

theorem saturate (m n k N H : ℕ) (B : R)
    (hm : m ≤ H) (h : m+n+k ≤ N) :
    Below ((1+4*B)^m * (1+2*B)^n * (1+B)^k) (cover N H B) := by
  let A := 1+4*B
  let D := 1+2*B
  have hB : Below (1+B) D := ⟨B,by unfold D;ring⟩
  have hD : Below D A := ⟨2*B,by unfold D A;ring⟩
  have fill : Below (1:R) (D^(N-(m+n+k))) := by
    simpa only [one_pow] using power (left (1:R) (2*B)) (N-(m+n+k))
  apply trans (mulLeft (power hB k) (A^m*D^n))
  apply trans (show Below (A^m*D^n*D^k) (A^m*D^(N-m)) from by
    have aux := mulLeft fill (A^m*D^n*D^k)
    rw [mul_one, mul_assoc (A^m*D^n), mul_assoc (A^m) (D^n) (D^k*D^(N-(m+n+k))),←pow_add,←pow_add,
      show n+(k+(N-(m+n+k)))=N-m by omega] at aux
    exact aux)
  have hj := mul (mulLeft (power hD (min N H-m)) (A^m)) (D^(N-min N H))
  rw [mul_assoc,←pow_add,←pow_add,
    show min N H-m+(N-min N H)=N-m by omega,show m+(min N H-m)=min N H by omega] at hj
  exact hj

def features (N r A o D : ℕ) (B : R) :=
  (1+4*B)^A*(1+2*B)^(r-A)*(1+4*B)^D*(1+2*B)^(o-D)*(1+B)^(N-r-o)

theorem features_bound {N L r A o D : ℕ} (B : R)
    (hA : A ≤ r) (hD : D ≤ o) (h : A+D ≤ 3) (hk : r+o ≤ N) (hl : N ≤ L) :
    Below (features N r A o D B) (cover L 3 B) := by
  have key := saturate (A+D) ((r-A)+(o-D)) (N-r-o) L 3 B h (by omega)
  rw [pow_add,pow_add] at key
  convert key using 1
  unfold features
  ring

theorem sum_const (n : ℕ) (A b : R) :
    choices n A (fun _ => b) = (1+A)^n*b := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [Choice.split,ih]
    have aux : choices n A (fun _ => A*b) = A*choices n A (fun _ => b) := by
      simp only [choices,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [aux,ih,pow_succ]
    ring

#print axioms features_bound
