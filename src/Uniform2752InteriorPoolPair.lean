import Uniform2752InteriorPool
import Uniform2752InteriorFoldCases

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.HM1Balance.PrefixFactor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace InteriorFold

structure Pool where
  size : ℕ → ℕ
  d : ℕ
  hd : 0 < d
  M : ∀ b, Fin (size b) → Fin (size (b+1)) → ℕ
  src : ∀ b, Fin (size b) → ℕ
  depth : ℕ
  init : Fin (size 0) → ℕ

def Pool.cost (p : Pool) :=
  ∑ i, p.init i * hornerEval p.size p.d p.M p.src p.depth i

theorem Pool.pay (p : Pool) (X : ∀ b, Fin (p.size b) → ℚ)
    (top : ∀ i, X p.depth i ≤ p.src p.depth i)
    (step : ∀ b < p.depth, ∀ i, X b i ≤ (p.src b i : ℚ) +
      (∑ j, (p.M b i j : ℚ) * X (b+1) j) / p.d) :
    ∑ i, (p.init i : ℚ) * X 0 i ≤ (p.cost : ℚ) := by
  simp only [Pool.cost, Nat.cast_sum, Nat.cast_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pool_upper p.size p.hd p.M p.src X p.depth top step i) (Nat.cast_nonneg _)

theorem pair_pooled {ι : Type} (k : Fin 3) (q : ℕ) (A : Bucket q → Ticket → Prop)
    (groups : Finset ι) (sched : ι → Bucket q → Ticket → ℚ)
    (pos : ∀ g ∈ groups, ∀ a r, 0 ≤ sched g a r)
    (dom : ∀ a r, interiorD k q a r → A a r → 1 ≤ ∑ g ∈ groups, sched g a r)
    (p : ι → Pool) (ticks : ℚ)
    (paid : ∀ g ∈ groups, avg (fun a : Bucket q => avg (sched g a)) ≤
      ((p g).cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))
    (cap : W k q * ((∑ g ∈ groups, (p g).cost : ℕ) : ℚ) /
      ((16 * 2^k.val : ℚ)^q * 2^200) ≤ ticks) :
    W k q * prob q (fun a r => interiorD k q a r ∧ A a r) ≤ ticks := by
  have hp : prob q (fun a r => interiorD k q a r ∧ A a r) ≤
      ∑ g ∈ groups, avg (fun a : Bucket q => avg (fun r : Ticket => sched g a r)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with h
    · exact dom a r h.1 h.2
    · exact sum_nonneg fun g hg => pos g hg a r
  have upper := mul_le_mul_of_nonneg_left (hp.trans (sum_le_sum paid)) (W_nonneg k q)
  rw [← Finset.sum_div, ← mul_div_assoc] at upper
  rw [Nat.cast_sum] at cap
  exact upper.trans cap

#print axioms Pool.pay
#print axioms pair_pooled

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
