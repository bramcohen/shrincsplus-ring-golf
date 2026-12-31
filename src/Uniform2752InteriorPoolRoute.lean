import Uniform2752InteriorPoolPair
import Uniform2752InteriorFoldHelpers

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.HM1Balance.PrefixFactor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace InteriorFold

theorem joint_of_pools {ι : Type}
    (groups : Fin 3 → ℕ → Finset ι)
    (sched : Fin 3 → (q : ℕ) → ι → Bucket q → Ticket → ℚ)
    (p : Fin 3 → ℕ → ι → Pool) (ticks : Fin 3 → ℕ → ℚ)
    (pos : ∀ k q, ∀ g ∈ groups k q, ∀ a r, 0 ≤ sched k q g a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ g ∈ groups k (i.val+1), sched k (i.val+1) g a r)
    (paid : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
      ∀ g ∈ groups k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (sched k (i.val+1) g a)) ≤
      ((p k (i.val+1) g).cost : ℚ) / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))
    (cap : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
      W k (i.val+1) * ((∑ g ∈ groups k (i.val+1), (p k (i.val+1) g).cost : ℕ) : ℚ) /
        ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200) ≤ ticks k (i.val+1))
    (total : ∑ k : Fin 3, ∑ i : Fin 28,
      (if 4 ≤ i.val+1 then ticks k (i.val+1) else 0) ≤ 2235481520) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine joint_fold Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) ticks spill_ceil ?_ ?_
  · intro k i hi
    exact pair_pooled k (i.val+1) (Helpers.A k (i.val+1))
      (groups k (i.val+1)) (sched k (i.val+1)) (pos k _) (dom k i hi)
      (p k (i.val+1)) (ticks k (i.val+1)) (paid k i hi) (cap k i hi)
  · have separate (P : Prop) [Decidable P] (n : ℕ) (x : ℚ) :
        (if P then (n : ℚ) + x else 0) =
          ((if P then n else 0 : ℕ) : ℚ) + (if P then x else 0) := by
      by_cases hp : P <;> simp [hp]
    simp only [separate, sum_add_distrib, ← Nat.cast_sum, spill_ceil_sum]
    refine (add_le_add (le_refl _) total).trans ?_
    norm_num

#print axioms joint_of_pools
end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
