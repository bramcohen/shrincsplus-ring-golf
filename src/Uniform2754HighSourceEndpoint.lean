import Uniform2754HighSourceLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

/-- Endpoint index e is zero-based. Its actual load is e+1. -/
def endpointWeight (k : Fin 3) (e : ℕ) :=
  ∑ i ∈ range 98, if dest k (i+1) = e ∧ Active k (i+1) then
      (10:ℚ)^6 * npos k * Load.common k.val (i+1) * (2048/2045:ℚ)^(e-i) else 0

theorem groupLift (k : Fin 3) (e : ℕ) :
    grouped k e ≤ endpointWeight k e * after k (e+1) := by
  rw [grouped,endpointWeight,sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases t : dest k (i+1) = e
  · by_cases a : Active k (i+1)
    · rw [if_pos t,weighted,if_pos a,if_pos (And.intro t a),mul_assoc _ _ (after k (e+1))]
      apply mul_le_mul_of_nonneg_left _ (by unfold Load.common; positivity)
      have h := tierCheck k ⟨i,mem_range.mp hi⟩ a
      dsimp only at h
      have g := lateLift k (n:=i+1) (e:=e+1) (by omega)
      simpa only [Nat.add_sub_add_right] using g
    rw [if_pos t,weighted,if_neg a,if_neg (fun x => a x.2),zero_mul]
  rw [if_neg t,if_neg (fun x => t x.1),zero_mul]

def EndpointQuote (k : Fin 3) (e : ℕ) :=
  endpointWeight k e * after k (e+1) ≤ (allocation k.val (e+1)).late / (2:ℚ)^20

theorem highBaseline (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction) :
    largeBill (during deepRate) ≤ 1531/10^6 :=
  reducedBaseline extra early (fun k e h => (groupLift k e).trans (late k e h)) corr
#print axioms groupLift
#print axioms highBaseline
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
