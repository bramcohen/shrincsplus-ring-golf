import Alias29ContactsPairStride
import Alias29ContactsPairKernelVectorEq
namespace Alias29.PairLite
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
def pin (X : ℕ) : Gain :=
  fun o t s => X^(s*6+t*2+if o then 1 else 0)
theorem pinEq (X j : ℕ) : flat (pin X) j=X^j := by
  simp only [flat,pin,decide_eq_true_eq]
  congr 1
  split <;> omega

def value (n : ℕ) (G : Gain) (X : ℕ) (o : Bool) (t : Fin 3) :=
  ∑ s ∈ range n,G o t.val s * X^s

theorem vectorPoly (n : ℕ) (G : Gain) (X : ℕ) :
    (∑ j ∈ range (n*6),flat G j * X^j) =
      ∑ t : Fin 3,∑ o : Bool,value n G (X^6) o t * X^(t.val*2+if o then 1 else 0) := by
  simp only [←pinEq X]
  rw [flatten]
  simp only [value,sum_mul,pinEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro s _
  rw [pin,mul_assoc,←pow_mul,←pow_add]
  rw [show s*6+t.val*2+(if o then 1 else 0) = 6*s+(t.val*2+if o then 1 else 0) by omega]

theorem foldedValue (n : ℕ) (G : Gain) (X M : ℕ) (g : ℕ → ℕ)
    (h : ∀ o t,value n G (X^6) o t=M*g t.val) :
    (∑ j ∈ range (n*6),flat G j * X^j) =
      M*(1+X)*(g 0+X^2*g 1+X^4*g 2) := by
  rw [vectorPoly]
  simp only [h,Fin.sum_univ_succ,Fin.sum_univ_zero,Fintype.sum_bool,Fin.val_succ,Fin.val_zero,
    if_true,Bool.false_eq_true,if_false]
  ring
#print axioms foldedValue
end Alias29.PairLite
