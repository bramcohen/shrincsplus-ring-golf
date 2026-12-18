import Uniform2754TransportBottomDriverFiber
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

theorem weighted_mean {I D : Type} [DecidableEq I] (ix : Finset D)
    (all : Finset I) (piece : D → Finset I) (s : Finset I)
    (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty)
    (p : D → ℚ) (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (f : I → ℚ) (g : D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, (∑ i ∈ piece x ∩ s, f i) ≤ ((piece x ∩ s).card : ℚ) * g x)
    (price : (∑ x ∈ ix, p x * g x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  have split : all ∩ s = ix.biUnion (fun x => piece x ∩ s) := by
    rw [cover]
    ext i
    simp only [mem_inter,mem_biUnion]
    grind
  have dj : Set.PairwiseDisjoint (↑ix : Set D) (fun x => piece x ∩ s) :=
    fun x _ y _ h => (dis x y h).mono inter_subset_left inter_subset_left
  have pos : (0 : ℚ) < (all ∩ s).card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right price pos.le)
  conv_lhs => rw [split,sum_biUnion dj]
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  refine le_trans (upper x hx) ?_
  rw [←law x hx,mul_right_comm,div_mul_cancel₀ _ pos.ne']

theorem fiber_mean {D I C : Type} [DecidableEq (C → Answer)] [Fintype I] [DecidableEq I]
    (ix : Finset D) (all : Finset (C → Answer)) (piece : D → Finset (C → Answer))
    (s : Finset (C → Answer)) (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty) (p : D → ℚ)
    (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (key : D → I → C) (inj : ∀ x ∈ ix, Function.Injective (key x))
    (stable : ∀ x ∈ ix, Fiber.Stable (key x) (piece x ∩ s))
    (f : (C → Answer) → ℚ) (g : Fiber.Coins I → D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, ∀ U ∈ piece x ∩ s, ∀ d ∈ Fiber.pool I,
      Fiber.Kept (key x) U d → f U ≤ g d x)
    (price : ∀ d ∈ Fiber.pool I, (∑ x ∈ ix, p x * g d x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  apply weighted_mean ix all piece s cover dis nonempty p law f
    (fun x => (∑ d ∈ Fiber.pool I, g d x) / (Fiber.pool I).card) cap
  · exact fun x hx => Fiber.average (key x) (inj x hx) _ (stable x hx) f _ (upper x hx)
  simp only [← mul_div_assoc,mul_sum]
  rw [← sum_div,div_le_iff₀ Fiber.pool_pos,sum_comm]
  refine le_trans (sum_le_sum price) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
#print axioms fiber_mean
end
end Uniform2754.Menu.Transport.QueueSite.Layout
