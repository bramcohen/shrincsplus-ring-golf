import Uniform2754TransportBottomDriverExchange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Uniform2754Menu
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Uniform2754.Compiler.Exchange
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {C Y : Type} [DecidableEq C] {n : ℕ}
variable (s : Finset (C → Y)) (p : (C → Y) → Schedule C Y n)

def move (z : State C Y n) := pass (p z.1) n z

def OpenOn : Prop :=
  ∀ T ∈ s, ∀ U, (∀ k, (∀ d i, (p T).key d i ≠ some k) → U k = T k) → U ∈ s ∧ p U = p T

theorem maintained (safe : OpenOn s p) (z : State C Y n) (h : z.1 ∈ s) :
    (move p z).1 ∈ s ∧ p (move p z).1 = p z.1 :=
  safe _ h _ (fun k hk => spared (p z.1) z n k (fun i _ => hk z.2 i))

variable [Fintype Y]

theorem reindex (safe : OpenOn s p) (reward : State C Y n → ℚ) :
    (∑ T ∈ s, ∑ d, reward (T,d)) = ∑ T ∈ s, ∑ d, reward (move p (T,d)) := by
  let active := s ×ˢ (univ : Finset (Fin n → Y))
  have inj : Set.InjOn (move p) ↑active := by
    intro x hx y hy he
    have a := (maintained s p safe x (mem_product.mp hx).1).2
    have b := (maintained s p safe y (mem_product.mp hy).1).2
    rw [he,b] at a
    unfold move at he
    rw [a] at he
    exact injective _ _ he
  have sub : active.image (move p) ⊆ active := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(maintained s p safe z (mem_product.mp hz).1).1,mem_univ _⟩
  have eq : active.image (move p) = active :=
    eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have e := sum_image (f:=reward) inj
  rw [eq] at e
  simpa only [active,sum_product] using e

theorem compare (safe : OpenOn s p) (reward : (C → Y) → ℚ) (bill : State C Y n → ℚ)
    (cover : ∀ T ∈ s, ∀ d, ∀ U ∈ s,
      (∀ k, (∀ i, (p T).key d i ≠ some k) → U k = T k) →
      (∀ i k, (p T).key d i = some k → U k = d i) →
      reward U ≤ bill (T,d)) :
    (∑ T ∈ s, ∑ _d : Fin n → Y, reward T) ≤ ∑ T ∈ s, ∑ d, bill (T,d) := by
  refine le_trans (reindex s p safe (fun z => reward z.1)).le ?_
  refine sum_le_sum fun T hT => sum_le_sum fun d _ => ?_
  exact cover T hT d _ (maintained s p safe (T,d) hT).1
    (fun k hk => spared (p T) (T,d) n k (fun i _ => hk i))
    (fun i k h => installed (p T) i (T,d) n k i.isLt h)

#print axioms compare
end
end Uniform2754.Compiler.Exchange

