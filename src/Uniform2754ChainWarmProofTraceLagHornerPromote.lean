import Uniform2754ChainWarmProofTraceLagHornerChoice
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {R : Type} [CommSemiring R]

def old (U V W : R) (N x y : ℕ) := W^y * V^(x-y) * U^(N-x)

def stock (U V W : R) (g G u c m j : ℕ) :=
  let N := g+(u+c+m-j)
  old U V W N (min N (g+c+m)) (min N (G+m))

def bill (A U V W : R) (g G u c m : ℕ) :=
  choices (u+c+m) A (stock U V W g G u c m)

def Weak (U V W S : R) :=
  ∀ N x y : ℕ, x ≤ N → y ≤ x →
    Below (old U V W N (min N (x+1)) y) (old U V W N x y * S)
def Strong (U V W S : R) :=
  ∀ N x y : ℕ, x ≤ N → y ≤ x →
    Below (old U V W N (min N (x+1)) (min N (y+1))) (old U V W N x y * S)

theorem initial (A U V W : R) (g G u : ℕ) (hg : G≤g) :
    bill A U V W g G u 0 0 = W^G*V^(g-G)*(U+A)^u := by
  simp only [bill,choices,stock,old,Nat.add_zero]
  rw [add_comm U A,add_pow,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (show g≤g+(u-i) by omega),min_eq_right (show G≤g+(u-i) by omega),show g+(u-i)-g=u-i by omega]
  ring

theorem addWeak (A U V W S : R) (g G u c : ℕ) (hg : G≤g) (wh : Weak U V W S) :
    Below (bill A U V W g G u (c+1) 0) (bill A U V W g G u c 0 * (V+A*S)) := by
  simp only [bill,Nat.add_zero,←Nat.add_assoc]
  apply grow
  · intro i hi
    simp only [stock,Nat.add_zero]
    let N := g+(u+c-i)
    have hN : g ≤ N := by unfold N;omega
    rw [show g+(u+(c+1)-i)=N+1 by unfold N;omega,
        show min (N+1) (g+(c+1))=min N (g+c)+1 by omega,
        min_eq_right (show G≤N+1 by omega),min_eq_right (show G≤g+(u+c-i) by omega)]
    change old U V W (N+1) (min N (g+c)+1) G = old U V W N (min N (g+c)) G * V
    rw [old,old,show min N (g+c)+1-G=min N (g+c)-G+1 by omega,
      Nat.add_sub_add_right,pow_succ]
    ring
  · intro i hi
    simp only [stock,Nat.add_zero]
    let N := g+(u+c-i)
    rw [show g+(u+(c+1)-(i+1))=N by unfold N;omega,
      show min N (g+(c+1))=min N (min N (g+c)+1) by omega]
    exact wh N (min N (g+c)) (min N G) (by omega) (by omega)

theorem addStrong (A U V W S : R) (g G u c m : ℕ) (hg : G≤g) (sh : Strong U V W S) :
    Below (bill A U V W g G u c (m+1)) (bill A U V W g G u c m * (W+A*S)) := by
  unfold bill
  rw [←Nat.add_assoc]
  apply grow
  · intro i hi
    unfold stock
    dsimp only
    let N := g+(u+c+m-i)
    rw [show g+(u+c+(m+1)-i)=N+1 by unfold N;omega,
        show min (N+1) (g+c+(m+1))=min N (g+c+m)+1 by omega,
        show min (N+1) (G+(m+1))=min N (G+m)+1 by omega]
    unfold old
    rw [Nat.add_sub_add_right,Nat.add_sub_add_right,pow_succ]
    ring
  · intro i _
    unfold stock
    dsimp only
    let N := g+(u+c+m-i)
    rw [show g+(u+c+(m+1)-(i+1))=N by unfold N;omega,
        show min N (g+c+(m+1))=min N (min N (g+c+m)+1) by omega,
        show min N (G+(m+1))=min N (min N (G+m)+1) by omega]
    exact sh N (min N (g+c+m)) (min N (G+m)) (by omega) (by omega)

#print axioms addWeak
#print axioms addStrong
