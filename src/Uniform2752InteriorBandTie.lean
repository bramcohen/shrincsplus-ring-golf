import Uniform2752InteriorBandEnds

/-! The initial sum only visits counts with positive weight with a
stored index. The final rows use flags zero and four and carry
the center scale on both components. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Boundary

variable {u q : ℕ} {p : Inputs} {guard : ℕ → ℕ → ℚ}
  {X : Type} [Fintype X] {init E : X → ℚ} {count : X → ℕ}

def last (p : Inputs) (flag c : ℕ) :=
  let v := (qlookup [(0,qvec p.T0),(4,qvec p.T4)] flag).getD []
  qat v (index 11 c)

theorem Ends.last_bound (h : Ends u q p guard) {flag c : ℕ}
    (ok : flag = 0 ∨ flag = 4) (hc : c ≤ 12) :
    guard flag c * 2^200 ≤ scale 11 c * (last p flag c).1 ∧
    scale 11 c * (last p flag c).2 = 0 := by
  rcases ok with rfl|rfl
  · refine ⟨h.T0.full c hc,?_⟩
    change scale 11 c * (qat (qvec p.T0) (index 11 c)).2 = 0
    rw [h.T0.marked c hc,mul_zero]
  refine ⟨h.T4.full c hc,?_⟩
  change scale 11 c * (qat (qvec p.T4) (index 11 c)).2 = 0
  rw [h.T4.marked c hc,mul_zero]

omit [Fintype X] in
theorem Ends.first_support (h : Ends u q p guard) (hq : q ≤ 28)
    (legal : ∀ s, init s ≠ 0 → count s ≤ q) :
    ∀ s, init s ≠ 0 → count s < p.initial.length := by
  intro s hs
  rw [h.initial.length]
  exact Nat.lt_succ_of_le ((legal s hs).trans hq)

theorem Ends.first_entry (h : Ends u q p guard)
    (init0 : ∀ s, 0 ≤ init s)
    (mass : ∀ c ≤ 28, ∑ s with count s = c, init s = (binomial u q c : ℚ))
    (cost : ∀ s, init s ≠ 0 → E s ≤
      scale 0 (count s) * (qat p.outputVec (index 0 (count s))).2) :
    ∀ c ∈ range p.initial.length, ∑ s with count s = c, init s * E s ≤
      (p.initial.getD c 0 : ℚ) * (qat p.outputVec c).2 := by
  intro c hc
  rw [h.initial.length,mem_range] at hc
  have le : c ≤ 28 := by omega
  rw [h.initial.exactWeight _ le,← mass _ le,sum_mul]
  refine sum_le_sum fun s hs => ?_
  by_cases z : init s = 0
  · simp [z]
  have bound := cost s z
  rw [(mem_filter.mp hs).2] at bound
  apply mul_le_mul_of_nonneg_left _ (init0 s)
  simpa [scale,index,centers,Nat.sub_eq_zero_of_le hc.le,min_eq_left hc.le] using bound

#print axioms Ends.last_bound
#print axioms Ends.first_entry
end Boundary
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
