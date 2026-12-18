import Uniform2754ChainWarmProofTraceLagHornerCold
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 980000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

def flagged (g G t : ℕ) (f : ℕ → ℕ → R) :=
  ∑ u ∈ range (G+1),
    if u≤t ∧ t-u≤g-G then
      ((G.choose u:R)*4^u)*(((g-G).choose (t-u):R)*2^(t-u))*f (g-t) (G-u)
    else 0

def select (v w : R) (g G t : ℕ) :=
  if G=0 then arrive v g t else hit v w (g-G) t

theorem mono {g G t : ℕ} (hg : G≤g) {f h : ℕ → ℕ → R}
    (h₀ : ∀ a b, b≤a → Below (f a b) (h a b)) :
    Below (flagged g G t f) (flagged g G t h) := by
  apply sum
  intro i hi
  have := mem_range.mp hi
  split
  · exact mulLeft (h₀ _ _ (by omega)) _
  · exact refl _

theorem flagged_sum (v w r : R) (g G t : ℕ) (hg : G≤g) (hG : G≤1) :
    flagged g G t (fun a b => w^b*v^(a-b)*r) = select v w g G t*r := by
  interval_cases G
  · simp [flagged,select,arrive]
    split
    · ring
    · next h => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [flagged,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    simp only [select,hit,arrive,Nat.one_ne_zero,if_false,zero_add,
      Nat.zero_le,true_and,Nat.sub_zero,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,
      pow_zero,pow_one,one_mul,Nat.sub_self]
    by_cases h : t=0
    · subst t
      simp
      ring
    · rw [if_neg h]
      have ht : 1≤t := by omega
      by_cases h₁ : t≤g-1
      · rw [if_pos h₁,if_pos (show 1≤t ∧ t-1≤g-1 by omega),
          show g-t-1=g-1-t by omega,show g-1-(t-1)=g-t by omega]
        ring
      rw [if_neg h₁,Nat.choose_eq_zero_of_lt (show g-1<t by omega)]
      by_cases h₂ : t-1≤g-1
      · rw [if_pos (show 1≤t ∧ t-1≤g-1 by omega),show g-1-(t-1)=g-t by omega]
        ring
      rw [if_neg (show ¬(1≤t ∧ t-1≤g-1) by omega),Nat.choose_eq_zero_of_lt (show g-1<t-1 by omega)]
      simp

#print axioms flagged_sum
