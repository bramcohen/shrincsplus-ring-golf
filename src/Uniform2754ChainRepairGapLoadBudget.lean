import Uniform2754HighSourceOrbitFirstDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.RepairTotal
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 21000


def fixed (k : Fin 3) (q : ℕ) := (allocation k.val q).complete + (allocation k.val q).prune
def base := ∑ k : Fin 3,∑ i∈range 98,(fixed k (i+1)+(allocation k.val (i+1)).late)
theorem fixedPaid : base = 1582594199 := by decide +kernel

def ticks (G : Fin 3 → ℕ → ℕ) := ∑ k : Fin 3,∑ i∈range 98,G k (i+1)
def earlyPrice (G : Fin 3 → ℕ → ℕ) (k : Fin 3) (q : ℕ) := fixed k q + G k q

theorem splitTicks (G : Fin 3 → ℕ → ℕ) :
    (∑ k : Fin 3,∑ i∈range 98,(earlyPrice G k (i+1)+(allocation k.val (i+1)).late)) =
    1582594199 + ticks G := by
  rw [←fixedPaid,base,ticks,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [earlyPrice,add_right_comm]

open Direct
theorem revised (G : Fin 3 → ℕ → ℕ) (slip : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) →
      weighted HighSource.before k (i+1) ≤ (earlyPrice G k (i+1):ℚ)/2^20 + slip k i)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤
      (((1582594199 + ticks G : ℕ):ℚ)/2^20 + reserve)/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ (add_le_add_right enough _)
  rw [←splitTicks]
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have left : weighted HighSource.before k (i+1) ≤ (earlyPrice G k (i+1):ℚ)/2^20 +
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
  linarith only [left,right]
#print axioms revised
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.RepairTotal
