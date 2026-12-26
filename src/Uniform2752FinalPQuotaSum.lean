import Alias29Owners

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the quota bound that the fee split of `hfeeAt`
needs, stated from main. `quota p w` (Alias29Owners 16) is
`share p.count advance start (card H) n w`, and the owner count at depth 0
sums to `card H` (`Tapes.allOwners`, Alias29Population 49; `allOwners.le` of the
sketch is `Eq.le` of that equality, as used in Alias29Owners 39).
* `quota_nonneg`: every quota is nonnegative (`creditNN`).
* `quotaSum_le_one`: `∑ w, quota p w ≤ 1` for every path length `n`
  (`totalShare` with `hq := p.allOwners.le`).
* `quotaSum_full`: the same sum restricted to the full routes, the ones with
  nonzero quota (`quotaNZ`), is at most 1 and equals the whole sum.
The hypotheses are jointly satisfiable: a positive helper count `card H` and
any tape family `p`; nothing else is assumed. -/

namespace Short2755.Primary.RootGame.Alias29
open Finset Moment
open scoped Classical
noncomputable section

variable {H : Type} [Fintype H] (p : Tapes H) {n : ℕ}

theorem quota_nonneg (w : Route n) : 0 ≤ quota p w := by
  unfold quota share
  exact div_nonneg (creditNN _ _ _ _ _) (Nat.cast_nonneg _)

theorem quotaSum_le_one : ∑ w : Route n, quota p w ≤ 1 :=
  totalShare p.count advance start (Fintype.card H) n p.allOwners.le

theorem quotaSum_full (hq : 0 < Fintype.card H) :
    ∑ w ∈ univ.filter (fun w : Route n => full p w), quota p w = ∑ w : Route n, quota p w := by
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : full p w
  · rw [if_pos h]
  · have e : quota p w = 0 := by
      by_contra hne
      exact h ((quotaNZ p hq w).mp hne)
    rw [if_neg h, e]

theorem quotaSum_full_le_one (hq : 0 < Fintype.card H) :
    ∑ w ∈ univ.filter (fun w : Route n => full p w), quota p w ≤ 1 :=
  (quotaSum_full p hq).le.trans (quotaSum_le_one p)

#print axioms quota_nonneg
#print axioms quotaSum_le_one
#print axioms quotaSum_full
#print axioms quotaSum_full_le_one
end
end Short2755.Primary.RootGame.Alias29
