import Mathlib

/-! RetainedContact (2) and (3), including rejected histories. -/
namespace Uniform2752.Heavy.Middle.Contact
open Finset
set_option autoImplicit false
noncomputable section

structure Block where
  incoming : ℕ
  arrivals : ℕ
  forced : Bool
  slots : ℕ
  radix : ℕ

namespace Block
variable (b : Block)

def extra := b.arrivals - b.forced.toNat
def runs := b.incoming + b.arrivals
def falling := (b.slots - b.incoming).descFactorial b.extra
def rate : ℚ := b.falling / (4096 : ℚ)^b.extra
def volume : ℚ := 1 / ((b.radix : ℚ)^(b.runs+1) * 16^b.runs * b.extra.factorial)
def cost : ℚ := b.falling /
  (4096^b.extra * ((b.radix : ℚ)^(b.runs+1) * 16^b.runs * b.extra.factorial))

theorem volume_nn : 0 ≤ b.volume := by unfold volume; positivity

theorem combine : b.rate * b.volume = b.cost := by
  rw [rate,volume,cost,div_mul_div_comm,mul_one]

theorem no_extra (h : b.arrivals = b.forced.toNat) : b.rate = 1 := by
  simp [rate,falling,extra,h]

end Block

abbrev Plan := Fin 11 → Block

def charge (p : Plan) (L : ℕ) : ℚ := 2^L * ∏ z, (p z).volume

theorem cancel (p : Plan) (L : ℕ) (T F W : ℚ)
    (h : T ≤ F * W * (∏ z, (p z).rate) / 2^L) :
    T * charge p L ≤ F * (W * ∏ z, (p z).cost) := by
  have hn : 0 ≤ ∏ z, (p z).volume := prod_nonneg fun z _ => (p z).volume_nn
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ charge p L by
    exact mul_nonneg (by positivity) hn)).trans_eq
  rw [charge,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc,← prod_mul_distrib]
  simp only [Block.combine,mul_assoc]

variable {I X : Type} [Fintype I] [Fintype X]

theorem contacts (p : X → Plan) (L : X → ℕ) (F : ℚ)
    (price : I → ℚ) (c : I → X → ℚ) (W : X → ℚ)
    (row : ∀ i, price i = ∑ x, c i x * charge (p x) (L x))
    (column : ∀ x, (∑ i, c i x) ≤ F * W x * (∏ z, (p x z).rate) / 2^(L x)) :
    (∑ i, price i) ≤ F * ∑ x, W x * ∏ z, (p x z).cost := by
  simp_rw [row]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact cancel _ _ _ _ _ (column x)

theorem near (H a b x y : ℚ) (left : a ≤ (1/2)*H*x) (right : b ≤ (1/2)*H*y) :
    a+b ≤ H*((x+y)/2) := by
  exact (add_le_add left right).trans_eq (by ring)

#print axioms Block.volume_nn
#print axioms Block.combine
#print axioms Block.no_extra
#print axioms cancel
#print axioms contacts
#print axioms near
end
end Uniform2752.Heavy.Middle.Contact
