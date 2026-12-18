import Uniform2754TransitionReleaseLag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.DeltaReturn
open Contacts Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def blocks (i rad : ℕ) := if i = 0 ∨ (rad = 2 ∧ i = 1) then 1 else 2
def rate (rad n : ℕ) := if 11 ≤ n then 1 else if 10 ≤ n ∨ rad = 1 then 2 else 4

-- No prepayment or mark is assumed. A hit means demand, even with the wider
-- demand definition used for the paired calculation.
theorem return_bound {a w : Path} {s i rad n age j : ℕ}
    (old : Released a w s rad) (r : rad = 1 ∨ rad = 2)
    (hit : Demand a w (s+n)) (hi : i < 4) (hj : j < 4)
    (elapsed : i+1+n = 4*age+j) :
    blocks i rad < age ∧ rate rad n ≤ 4 ∧
    (rad = 1 → rate rad n ≤ 2) ∧ (4 ≤ age → rate rad n = 1) ∧
    (age = 2 → (rad = 1 → i = 0 ∧ j = 3) ∧ (rad = 2 → i+2 ≤ j)) ∧
    ceiling (2^n)*4096 ≤ rate rad n * (2*2^n) := by
  have h := ageNarrow old (by omega) hit
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold blocks; split <;> omega
  · unfold rate; split_ifs <;> omega
  · unfold rate; split_ifs <;> omega
  · unfold rate; split_ifs <;> omega
  · omega
  · have t : ceiling (2^n)*2048 ≤ rate rad n * 2^n := by
      apply byAge (by omega)
      all_goals unfold rate; split_ifs <;> omega
    rw [← Nat.mul_assoc, Nat.mul_right_comm _ 2]
    omega

theorem single_cap {a w : Path} {s i rad n age j : ℕ}
    (old : Released a w s rad) (r : rad = 1 ∨ rad = 2)
    (hit : Demand a w (s+n)) (hi : i < 4) (hj : j < 4)
    (elapsed : i+1+n = 4*age+j) :
    ceiling (2^n)*4096 ≤ (if rad = 1 then 2 else 4) * (2*2^n) := by
  obtain ⟨_,u,v,_,_,h⟩ := return_bound old r hit hi hj elapsed
  exact h.trans (Nat.mul_le_mul_right _ (by split <;> omega))

#print axioms return_bound
#print axioms single_cap
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.DeltaReturn
