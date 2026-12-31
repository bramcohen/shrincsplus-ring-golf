import Uniform2754ChainLateProofDpDirectBundle

/-! LateFormula2752. A single convolution coefficient has at most L terms. -/
namespace Uniform2754.LateProduct.Fast
open Finset Alias29.Radix Uniform2754.DirectKernel
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2048

theorem diagonalCarry {G L : ℕ} (v : Fin G → Fin L → ℕ) (a : Fin L → ℕ)
    (hl : 0 < L) (len : L ≤ 116) (hv : ∀ h i, v h i ≤ 2^425)
    (ha : ∀ j, a j ≤ 2^336) (g : Fin G) :
    unpack (2^768) (bundle (2^768) v * Uniform2754.DirectKernel.columns (2^768) a)
      (g.val*L+(L-1)) = ∑ i, v g i * a i := by
  let R : ℕ := 2^768
  let w := fun p : Fin G × Fin L × Fin L => v p.1 p.2.1 * a p.2.2
  let d := fun p : Fin G × Fin L × Fin L => p.1.val*L+p.2.1.val+(L-1-p.2.2.val)
  have eq : bundle R v * Uniform2754.DirectKernel.columns R a = pack R w d := by
    unfold bundle Uniform2754.DirectKernel.columns pack
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [w,d,pow_add]
    ring
  have cap (h : Fin G) : h.val*L+L ≤ G*L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L h.isLt
  have room (t : ℕ) : atDegree w d t < R := by
    let S := univ.filter fun p => d p = t
    have small : S.card ≤ L := by
      refine le_trans (b := (univ : Finset (Fin L)).card) ?_ (by simp)
      refine card_le_card_of_injOn (fun p => p.2.2) (fun _ _ => mem_univ _) ?_
      rintro ⟨h,i,j⟩ hp ⟨h',i',j'⟩ hq he
      change j = j' at he
      subst j'
      have ep := (mem_filter.mp hp).2
      have eq' := (mem_filter.mp hq).2
      dsimp only [d] at ep eq'
      have same : h.val = h'.val := by
        rcases lt_trichotomy h.val h'.val with lt | e | gt
        · have step := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
          rw [Nat.succ_mul] at step
          omega
        · exact e
        · have step := Nat.mul_le_mul_right L (Nat.succ_le_of_lt gt)
          rw [Nat.succ_mul] at step
          omega
      have eh := Fin.ext same
      subst h'
      have ei : i = i' := Fin.ext (by omega)
      subst i'
      rfl
    calc
      atDegree w d t ≤ ∑ _p ∈ S, (2:ℕ)^425 * 2^336 :=
        sum_le_sum fun p _ => Nat.mul_le_mul (hv p.1 p.2.1) (ha p.2.2)
      _ = S.card * (2^425 * 2^336) := by simp
      _ ≤ 116 * (2^425 * 2^336) := Nat.mul_le_mul_right _ (small.trans len)
      _ < R := by unfold R; decide +kernel
  have all : ∀ p ∈ univ, d p ∈ range (G*L+L) := by
    intro p _
    apply mem_range.mpr
    have := cap p.1
    unfold d
    omega
  have packed : pack R w d = encode R (G*L+L) (atDegree w d) := by
    rw [pack,← sum_fiberwise_of_maps_to all, encode]
    apply sum_congr rfl
    intro j _
    rw [atDegree,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  change unpack R (bundle R v * Uniform2754.DirectKernel.columns R a) _ = _
  rw [eq, packed, extract R (by unfold R; positivity) _ _ (fun t _ => room t) _
    (by have := cap g; omega)]
  unfold atDegree
  rw [sum_filter]
  simp only [Fintype.sum_prod_type,d,w,alignment,ite_and]
  rw [sum_eq_single g]
  · simp
  · intro h _ ne
    simp [ne]
  · simp

#print axioms diagonalCarry
end Uniform2754.LateProduct.Fast
