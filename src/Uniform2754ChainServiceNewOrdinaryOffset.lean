import Uniform2754ChainServiceNewOrdinary
import Uniform2753ServiceOffsetCharge
set_option autoImplicit false

/-! `Ordinary.linear` with offsets. The statement is `linear` with `chargeBound` replaced by
`chargeBoundOff`. Hypotheses added to `linear`: an offset function `k`; `low : LowOff m k ls`
(every line is non-negative at the two zero-cost indices); `over`, the offset overhead inequality
for every target `T` (in place of `fit : fits m C k d = true`); and the line test is `approvedOff`. -/
namespace Uniform2753.Service.Fee.Ordinary
open Uniform2753.Bridge.Tree Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

theorem linearOff {z : ℝ} {zn wt C n m d b : ℕ} {l r : Uniform2753.Bridge.Tree.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List Row} (k : ℕ → ℕ)
    (hz : 1 ≤ z) (hn : z * S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (low : LowOff m k ls)
    (over : ∀ T, 0 < T → ((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k ≤ T + (d : ℝ) / S)
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOK ls m d 0 n 0 S rs = true) :
    Table z wt (.join m C n l r) (S :: expand 0 rs) := by
  obtain ⟨mon, h⟩ := sheet rows
  refine ⟨⟨mon, rfl⟩, .join a.2 c.2 ?_⟩
  intro j hj
  letI : NeZero m := ⟨hm.ne'⟩
  rw [stepEq]
  rcases Nat.eq_zero_or_pos j with e | ht
  · subst j
    have zero (u : Tape C (Fin m)) : reach u 0 = 0 := by
      apply Nat.eq_zero_of_not_pos
      unfold reach
      rw [lt_tauH]
      simp
    simp [zero, cost, ordinate, a.1.2, c.1.2, S_pos.ne']
  exact chargeBoundOff k hz hn hc ha hb hm ht low (over j ht) app (h j ht hj)

#print axioms linearOff
end
end Uniform2753.Service.Fee.Ordinary
