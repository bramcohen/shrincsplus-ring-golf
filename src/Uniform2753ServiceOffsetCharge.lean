import Uniform2753ServiceOffset
import Uniform2754ChainServiceNewPrefixFee
set_option autoImplicit false

/-! The charge bound with offsets: the statement of `chargeBound` (`Uniform2754ChainServiceNewPrice`)
with the line test `approvedOff` and the offset overhead sum `workloadOff` in place of `approved` and
`workload`. Hypotheses added to the offset-free statement: the offset function `k`; `low`, that every
line is non-negative at the two zero-cost indices (`m * k i * slope ≤ intercept` for `i < 2`);
and `over`, the overhead inequality that `fits` gives without offsets, stated for the offset sum. -/
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
open Alias29.SearchCost (S S_pos Pl grid cost)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

/-- Every line passes the offset test on the grid `q`. -/
def approvedOff (m : ℕ) (k : ℕ → ℕ) (q : Pl) (ls : List Line) : Bool :=
  ls.all fun l => decide (0 < l.scale) && l.checkOff m k 2 q

/-- The offsets are harmless at the two zero-cost indices, for every line. -/
def LowOff (m : ℕ) (k : ℕ → ℕ) (ls : List Line) : Prop :=
  ∀ l ∈ ls, ∀ i < 2, m * k i * l.slope ≤ l.intercept

theorem chargeBoundOff {z : ℝ} {zn C T m d b y extra : ℕ} {ls : List Line} (k : ℕ → ℕ)
    {A B : List ℕ} (hz : 1 ≤ z) (hn : z * S ≤ zn) (hc : 0 < C)
    (ha : C < A.length) (hb : C < B.length)
    (hm : 0 < m) (ht : 0 < T) (low : LowOff m k ls)
    (over : ((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k ≤ T + (d : ℝ) / S)
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true)
    (pay : Charge ls m d extra T y) :
    letI : NeZero m := ⟨hm.ne'⟩
    (𝔼 u : Tape C (Fin m), cost z A B (reach u T)) ≤ ((y - extra : ℕ) : ℝ) / S := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨_, _, i, hi, h⟩ := pay
  have mem : pick ls i ∈ ls := by
    unfold pick
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem _
  have ok := List.all_eq_true.mp app _ mem
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (envelopeOff (b := b) hc ht k _ ok.1 (zero_le_one.trans hz) hn ha hb (low _ mem) ok.2).trans
    (Line.paidOff ok.1 k over h)

#print axioms chargeBoundOff
end
end Uniform2753.Service.Fee
