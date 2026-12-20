import Uniform2754ChainWarmProofTraceShadowRoundQ
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! One route step on rounded entries (UNTESTED).
A destination entry is `upQ e (sum_i w i * x' i)` where `x'` are stored upper-rounded sources and
`w >= 0` are the cube rates. `stepQ_ge`: if `x i <= x' i` the rounded entry dominates the exact
sum `sum_i w i * x i`. `stepQ_lt`: rounding adds less than `2^-e`. `stepQ_err`: if the sources carry
an error `x' i <= x i + d` the destination carries at most `d * sum_i w i + 2^-e`.
Consumer: one stage of the upper-rounded class recurrence in w7's ShadowClasses / ShadowUpper
(destination entry = rounded sum over the routed sources); iterate with `iter_bound`
(ShadowRoundIter). -/

namespace WarmCore.Intake.Shadow

theorem stepQ_ge (e : ℕ) {ι : Type*} (S : Finset ι) (w x x' : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, x i ≤ x' i) :
    ∑ i ∈ S, w i * x i ≤ upQ e (∑ i ∈ S, w i * x' i) :=
  le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i)) (upQ_ge e _)

theorem stepQ_lt (e : ℕ) {ι : Type*} (S : Finset ι) (w x' : ι → ℚ) :
    upQ e (∑ i ∈ S, w i * x' i) < ∑ i ∈ S, w i * x' i + 1 / 2 ^ e :=
  upQ_lt e _

theorem stepQ_err (e : ℕ) {ι : Type*} (S : Finset ι) (w x x' : ι → ℚ) (d : ℚ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i ∈ S, x' i ≤ x i + d) :
    upQ e (∑ i ∈ S, w i * x' i) < ∑ i ∈ S, w i * x i + d * ∑ i ∈ S, w i + 1 / 2 ^ e := by
  have h1 : ∑ i ∈ S, w i * x' i ≤ ∑ i ∈ S, w i * (x i + d) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i)
  have h2 : ∑ i ∈ S, w i * (x i + d) = ∑ i ∈ S, w i * x i + d * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := stepQ_lt e S w x'
  linarith

#print axioms stepQ_ge
#print axioms stepQ_lt
#print axioms stepQ_err

end WarmCore.Intake.Shadow
