import HeavyWordProduct2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Polynomial
variable {R L : Type} [Fintype L] (below : R → R → Fin 4 → Bool)

def common (z : R) (b : Word) (x : L → Draw R) : Mask :=
  univ.filter fun i => ∀ l, i ∈ mask below z b (x l)

def survivors (b : Word) (x : L → Draw R) := ∑ i, live (whenExit b (x i))

theorem common_iff (z : R) (b : Word) (x : L → Draw R) (I : Mask) :
    I ⊆ common below z b x ↔ ∀ l, I ⊆ mask below z b (x l) := by
  simp only [common,Finset.subset_iff,mem_filter,mem_univ,true_and]
  exact ⟨fun h l i hi => h i hi l,fun h i hi l => h l i hi⟩

theorem product_eq (z : R) (b : Word) (x : L → Draw R) (I : Mask) :
    (∏ i, atom below z b I (x i)) =
      if I ⊆ common below z b x then (X : Polynomial ℕ)^survivors b x else 0 := by
  rw [common_iff]
  split
  · rename_i h
    rw [survivors,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => if_pos (h i)
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (show atom below z b I (x i) = 0 from if_neg hi)

variable [Fintype R] (S : L → Finset (Fin 5))

def feasible (b : Word) (h : ℕ) := (draws R S).filter fun x => survivors b x = h

theorem block_coeff (z : R) (b : Word) (I : Mask) (h : ℕ) :
    (block below S z I).coeff h =
      ((feasible (R:=R) S b h).filter fun x => I ⊆ common below z b x).card := by
  rw [block_eq below S z b I,finsetSum_coeff,feasible,filter_filter,card_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [product_eq]
  by_cases m : I ⊆ common below z b x <;> by_cases e : survivors b x = h <;>
    simp [m,e,coeff_X_pow,eq_comm]

theorem mask_count (z : R) (b : Word) (M : Mask) (h : ℕ) :
    recover (fun I => (block below S z I).coeff h) M =
      (((feasible (R:=R) S b h).filter fun x => common below z b x = M).card : ℤ) := by
  simp_rw [fun I => block_coeff below S z b I h]
  exact exact_count _ _ _

#print axioms common_iff
#print axioms product_eq
#print axioms block_coeff
#print axioms mask_count
end Words
end
end Uniform2752.Heavy.Middle
