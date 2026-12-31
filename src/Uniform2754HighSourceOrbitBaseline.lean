import Alias29ContactsPairSite
import Uniform2754HighSourceOrbitDualQuota
import Uniform2754HighSourceOrbitReviewed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 21000

def prior (k : Fin 3) (q : ℕ) :=
  if Active k q then (10:ℚ)^6 * npos k * Load.common k.val q else 0

def stage (k : Fin 3) (q i : ℕ) := prior k q * occurrenceCost (deepAt i) k q

theorem weightedEq (k : Fin 3) (q : ℕ) :
    weighted HighSource.before k q =
      ∑ j : Fin 44, if j.val < 26 then stage k q j.val else 0 := by
  unfold weighted HighSource.before stage prior
  split
  · rw [mul_sum]
    exact sum_congr rfl (fun j _ => by split <;> simp)
  simp

def earlyPrice (k : Fin 3) (q : ℕ) :=
    OrbitPrices.reduced k.val q + (allocation k.val q).gap +
    (allocation k.val q).prune + OrbitReviewed.increase true k.val q

theorem rest (slip : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) →
      weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 + slip k i)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (reserve : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ OrbitPrices.reserve) :
    largeBill (during deepRate) ≤
      ((OrbitReviewed.total true false false:ℚ)/2^20 + OrbitPrices.reserve)/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ (add_le_add_right reserve _)
  unfold OrbitReviewed.total
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have left : weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 +
      (if Active k (i+1) then slip k i else 0) := by
    by_cases a : Active k (i+1)
    · rw [if_pos a];exact early k i (mem_range.mp hi) a
    rw [weighted,if_neg a,if_neg a]
    positivity
  have right : grouped k i ≤ ((allocation k.val (i+1)).late:ℚ)/2^20 := by
    by_cases a : AtEndpoint k i
    · exact (groupLift k i).trans (late k i a)
    have g : grouped k i=0 := by
      apply sum_eq_zero
      intro j hj
      by_cases m : dest k (j+1)=i
      · have n : ¬Active k (j+1) := fun r => a ⟨j,mem_range.mp hj,r,m⟩
        simp only [if_pos m,weighted,if_neg n]
      exact if_neg m
    rw [g]
    positivity
  simp only [OrbitSpare.optionRow,Bool.false_eq_true,if_false,tsub_zero,Nat.cast_add]
  simp only [earlyPrice,Nat.cast_add] at left
  linarith only [left,right]
#print axioms rest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
