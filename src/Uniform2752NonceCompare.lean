import Uniform2752NonceUnion
import Uniform2752NonceExposure
import Uniform2752NonceRow

/-! Assemble the three local error terms per test before summing over tests. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

variable {Z Y : Type} [Fintype Z] [Fintype Y]

theorem countCast (E : Z → Prop) (b : ℚ)
    (h : ((univ.filter E).card : ℝ) ≤ (Fintype.card Z : ℝ) * (b : ℝ)) :
    (∑ z, ind (E z)) ≤ Fintype.card Z * b := by
  unfold ind
  rw [sum_boole]
  exact_mod_cast h

theorem localTail (E : Z → Prop) (k : ℕ)
    (h : ((univ.filter E).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^k) :
    (∑ z, ind (E z)) ≤ Fintype.card Z * (1 / 2^k : ℚ) := by
  apply countCast
  push_cast
  rwa [mul_one_div]

theorem comparison (test : Z → Prop) (pre : Bool × Y → Z → Prop)
    (over : Y → Z → Prop) (clip : Z → Prop)
    (labels : Fintype.card Y = 131 * 2^121)
    (cover : ∀ z, test z → (∃ a, pre a z) ∨ (∃ y, over y z) ∨ clip z)
    (preimage : ∀ a, ((univ.filter (pre a)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095)
    (bucket : ∀ y, ((univ.filter (over y)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^2042)
    (collision : ((univ.filter clip).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095) :
    (∑ z, ind (test z)) ≤ Fintype.card Z * testFee := by
  have a := unionCount (fun z => ∃ i, pre i z) pre (fun _ h => h) _
    (fun i => localTail _ 4095 (preimage i))
  have b := unionCount (fun z => ∃ i, over i z) over (fun _ h => h) _
    (fun i => localTail _ 2042 (bucket i))
  have c := localTail _ 4095 collision
  have pw (z) : ind (test z) ≤ ind (∃ i, pre i z) + ind (∃ i, over i z) + ind (clip z) := by
    have u := ind_nn (∃ i, pre i z)
    have v := ind_nn (∃ i, over i z)
    have w := ind_nn (clip z)
    by_cases h : test z
    · rw [ind_one h]
      rcases cover z h with l | l | l <;> linarith [ind_one l]
    · rw [show ind (test z) = 0 by simp [ind,h]]
      exact add_nonneg (add_nonneg u v) w
  have s := sum_le_sum (s := univ) (fun z _ => pw z)
  rw [sum_add_distrib, sum_add_distrib] at s
  refine s.trans ((add_le_add (add_le_add a b) c).trans ?_)
  rw [Fintype.card_prod, Fintype.card_bool, labels]
  unfold testFee
  push_cast
  exact le_of_eq (by ring)

theorem firstComparison (first : Z → Prop) (price : ℝ)
    (distinctInputs : ((univ.filter first).card : ℝ) ≤ Fintype.card Z * price)
    (map : price ≤ fee) :
    (∑ z, ind (first z)) ≤ Fintype.card Z * Short2755.Windows.floorQ := by
  apply countCast
  exact distinctInputs.trans (mul_le_mul_of_nonneg_left
    (by simpa [fee, Short2755.Windows.floorQ] using map) (Nat.cast_nonneg _))

#print axioms countCast
#print axioms localTail
#print axioms comparison
#print axioms firstComparison
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
