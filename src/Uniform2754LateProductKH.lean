import Uniform2754LateProductH
import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainRadiusProofJointShiftLastTag

/-! Coefficients of the mixed subtotal grouped by outgoing bit, tag and survivor count. -/
namespace Uniform2754.LateProduct

open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Forest.Single.Prefix Mixed.Kernel Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- One radix and packed matrix per lane pair and transition. -/
def rates (u b : ℕ) : Deck := fun e l i o t =>
  let L := 28-(e+l)
  let R := matrix u b e l 1 1 L i o t + 1
  (R, matrix u b e l R (R^(L+e+l+1)) L i o t)

def K (u b k e l : ℕ) (i o : Bool) (t s : ℕ) : ℕ :=
  atCell (rates u b) 28 k e l i o t s

private theorem K_fetch (u b k e l : ℕ) (i o : Bool) (t : Fin 3) (s : ℕ)
    (h : k+e+l ≤ 28) :
    K u b k e l i o t.val s = fetch u b e l (28-(e+l)) i o t k s := by
  simp only [K, atCell, rates, fetch, slab, radixFor, unpackAt,
    show 28-(e+l)+e+l+1 = 28+1 by omega]

theorem subtotal_eq {u b k e l : ℕ} (i : Bool) (h : k+e+l ≤ 28)
    (F : Bool → ℕ → ℕ → ℕ) :
    Mixed.subtotal u b k (Mixed.lane e l) i (fun d t s => F (pending d) t s) =
      ∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (k+e+l+1), K u b k e l i o t s * F o t s := by
  refine (collect u b e l (28-(e+l)) i k (by omega) F).trans ?_
  simp_rw [← Fin.sum_univ_eq_sum_range (n := 3)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp only [K_fetch u b k e l i _ t _ h]

theorem K_lt {u b k e l t s : ℕ} {i o : Bool} (h : k+e+l ≤ 28)
    (ht : t < 3) (hs : s ≤ k+e+l) (hne : K u b k e l i o t s ≠ 0)
    (ht0 : t ≠ 0) : s < k+e+l := by
  apply lt_of_le_of_ne hs
  intro eq
  apply hne
  rw [K_fetch u b k e l i o ⟨t,ht⟩ s h, fetchEq _ _ _ _ _ _ _ _ _ _ (by omega) hs]
  subst s
  unfold Mixed.Kernel.channel
  apply sum_eq_zero
  intro d _
  split
  · let m := needMask i d
    have hz : (⟨t,ht⟩ : Fin 3) ≠ 0 := fun a => ht0 (congrArg Fin.val a)
    have a := Duty.Numeric.lastPremium u b k (lanes e l) m d false
    have z := Duty.Numeric.lastPremium u b k (lanes e l) m d true
    change Mixed.Kernel.lineItem m (unitCoeff u b k (lanes e l) m false d (populationSize k (lanes e l)))
      (unitCoeff u b k (lanes e l) m true d (populationSize k (lanes e l))) ⟨t,ht⟩ = 0
    by_cases hm : m.Nonempty
    · rw [if_pos hm] at a
      simp [Mixed.Kernel.lineItem, hm, a]
    · rw [if_neg hm] at z
      simp [Mixed.Kernel.lineItem, hm, hz, z]
  · rfl

#print axioms subtotal_eq
#print axioms K_lt
end
end Uniform2754.LateProduct
