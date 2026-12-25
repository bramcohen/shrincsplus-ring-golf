import Uniform2752SearchJudge

/-! Statement and proofs; built by the lead before landing.

The 2,752 signing loop. `fullUP2752` is the existing `Alias29.Images.FieldTree.Sr.fullUP` with the
judge `accU (skipOK l) l t` replaced by `Uniform2752.JudgeAll.judgeAll l t`. The four items listed
in the header of `Uniform2752SearchLink` are stated here.

* (a) `SkipBudget`: `SKIP_K + 1 = 14`. On main `SKIP_K = 13` and `Judge.stop` fires on the refusal
  that finds `j = 0`, so the loop ends at the 14th refusal. Proved (`skipBudget`).
* (b) `OffersCount l tr`: the root list length of the loop tree is `(data l).offers`. The unfolding of
  `fullUP2752` on a join is proved (`fullUP2752_join`, `fullUP2752_offers`); the equation for the
  concrete tree is the hypothesis.
* (c) `OracleLemma`: `Uniform2752.Draft.LoopModel` for this loop. Hypothesis.
* (d) `AttemptUnion`: the SignCounter union bound. Hypothesis.
* `loop2752_bound` combines (c) and (d) with `search_link_judgeAll`. -/

set_option autoImplicit false

namespace Uniform2752.Loop2752

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr

/-- The 2,752 signing loop: `fullUP` with the judge `judgeAll l t` (layer `l`, carry `t`). -/
def fullUP2752 (c : Ctx) (l t : ℕ) (tr : Tr) (k : ℕ) :=
  fullUP c (Uniform2752.JudgeAll.judgeAll l t) tr k

/-- Unfolding on a join node: the first phase with `n` offers and `SKIP_K` refusals left. -/
theorem fullUP2752_join (c : Ctx) (l t b n : ℕ) (tl tr : Tr) (k : ℕ) :
    fullUP2752 c l t (Tr.join b n tl tr) k =
      tryP c (Uniform2752.JudgeAll.judgeAll l t) b tl tr k (tl.cap + tr.cap + 1) n SKIP_K
        ⟨PSt.init tl, PSt.init tr, 0, []⟩ := by
  rfl

/-- (a) The refusal budget: the loop stops at the 14th refusal, as in the model (`14`). -/
def SkipBudget : Prop := SKIP_K + 1 = 14

/-- (a) proved. (The literal `SKIP_K = 14` is false: `SKIP_K = 13`.) -/
theorem skipBudget : SkipBudget := by
  unfold SkipBudget SKIP_K
  rfl

/-- (b) The offers count: the root list length of the loop tree `tr` for layer `l` is
`(data l).offers`. Discharged by evaluating the root node of the tree the signer uses
(`Uniform2752.JoinTails.root_offers` gives the widths side; the missing piece is the link from the
`Tr` of `Alias29ColumnFamilyShapes.model` to those widths). -/
def OffersCount (l : ℕ) (tr : Tr) : Prop :=
  ∃ (b : ℕ) (tl tr' : Tr), tr = Tr.join b (Uniform2752.CountScreen.data l).offers tl tr'

/-- With (b), the loop runs the first phase with exactly `(data l).offers` offers. -/
theorem fullUP2752_offers {l : ℕ} {tr : Tr} (h : OffersCount l tr) (c : Ctx) (t k : ℕ) :
    ∃ (b : ℕ) (tl tr' : Tr), fullUP2752 c l t tr k =
      tryP c (Uniform2752.JudgeAll.judgeAll l t) b tl tr' k (tl.cap + tr'.cap + 1)
        (Uniform2752.CountScreen.data l).offers SKIP_K ⟨PSt.init tl, PSt.init tr', 0, []⟩ := by
  obtain ⟨b, tl, tr', e⟩ := h
  exact ⟨b, tl, tr', by rw [e]; exact fullUP2752_join c l t b _ tl tr' k⟩

/-- (c) The oracle probability lemma for this loop. `fail_prob` is the probability over a random
oracle that `evalWithAnswerFn h (fullUP2752 c l t tr k) = none` on the good-tree event of
`failSpace`. Discharged by a paper argument: the answers of the `offers` offers and of the
refusals are fresh independent uniform draws (each offered pair is a new query), so the loop fails
only if all offers miss `selectedDraws` or 14 draws land in `allDraws \ selectedDraws`. -/
def OracleLemma (l c : ℕ) (fail_prob : ℚ) : Prop :=
  Uniform2752.Draft.LoopModel l c fail_prob

/-- (d) The SignCounter union bound: the failure probability of the whole signing is at most the
number of attempts `slots` times the failure probability of one attempt. Discharged from
`SignCounter*` (`Tail.paths`: the counters `x18/x19/x20` bound the attempts by `slots`). The
attempts are not independent on main: the loop counter in the query is the constant 0
(`Alias29ColumnFamilyTopWire:18`, `query := wireHWots x.l x.tree x.leaf 0 x.a x.b`, and `offP` has
no counter parameter, `Alias29SrSpec:302`), so a second attempt at the same layer and position
repeats the same queries. `slots`, `attempt` and `total` are free rationals tied to no defined
probability, so this definition is only the arithmetic shape of a union bound; with `slots = 26`
it gives about `2^-14.4` at layer 0, which is not the completeness target. -/
def AttemptUnion (slots : ℕ) (attempt total : ℚ) : Prop :=
  total ≤ (slots : ℚ) * attempt

/-- Conclusion from (c) and (d): the total failure probability over `slots` attempts is at most
`slots` times the target bound of one attempt. -/
theorem loop2752_bound {l c : ℕ} (hl : l < 4) (hc : c < Uniform2752.CountScreen.newCT l)
    {slots : ℕ} {attempt total : ℚ}
    (hc' : OracleLemma l c attempt) (hd : AttemptUnion slots attempt total) :
    total ≤ (slots : ℚ) *
      (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l) := by
  have h1 := (Uniform2752.SearchJudge.search_link_judgeAll hl hc hc').2.2
  have h2 : (slots : ℚ) * attempt ≤ (slots : ℚ) *
      (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg slots)
  exact hd.trans h2

#print axioms fullUP2752_join
#print axioms skipBudget
#print axioms fullUP2752_offers
#print axioms loop2752_bound
end Uniform2752.Loop2752
