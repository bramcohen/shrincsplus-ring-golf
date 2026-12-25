import Uniform2752Loop2752

/-! Statement and proofs; built by the lead before landing.

Case (a). The loop that `Uniform2752.Loop2752.loop2752_bound` bounds is
`Alias29.Images.FieldTree.Sr.fullUP c A tr k` (Alias29SrSpec:330), and its judge `A : Judge` is a
PARAMETER (`fullUP c A (.join b n tl tr) k = tryP c A b tl tr k (tl.cap + tr.cap + 1) n SKIP_K ...`).
So `fullUP2752 c l t tr k := fullUP c (judgeAll l t) tr k` is that loop with the judge `judgeAll l t`;
nothing is hard-wired and no new loop definition is needed. `fullUP2752_judge` states this by `rfl`.

What the theorem uses. `Uniform2752.SearchJudge.search_link_judgeAll` supplies, for `judgeAll`, the
decoder link and the rank link (both proved there) and the final inequality, from the hypothesis
`Uniform2752.Draft.LoopModel l c fail_prob`. It does not supply the `miss_le` field: that field
(the bound of `fail_prob` by `loss + missFraction .. offers + missFraction .. 14`) is what
`OracleLemma` assumes, as part of `LoopModel`; `search_link_judgeAll` consumes it and turns it into
`fail_prob <= share / 10000 / 2 ^ bits` through `search_bound`. Of the three named hypotheses,
`loop_judge_bound` uses `OracleLemma` and `AttemptUnion` only. `OffersCount` is not used by the bound
(the `offers` in `miss_le` is `(data l).offers` by definition of the model); it is used by the
unfolding `loop_judge_offers`, which says the loop run is the first phase with `(data l).offers`
offers, the fact that `OracleLemma`'s paper proof needs.
`LoopModel.fresh` is `True` on main, so `OracleLemma` is exactly `miss_le`.

Hypotheses: `OracleLemma` is discharged by the paper argument on independent fresh oracle answers;
`AttemptUnion` by the `SignCounter*` attempt bound; `OffersCount` by evaluating the root node of the
tree the signer uses. None is proved here.

Program image. On main no statement says a program image runs `fullUP2752`. The image statements tie
`Sign.image` to the OLD judge: `Alias29SrAll.lean:244,262` (`ms_sign`, `ms_spec_sign : MsSpec3
Sign.image Sign.PC_CODE_ms_search`), `Alias29SrShared.lean:304` (`signAt : SrAt Sign.image
Sign.PC_CODE_ms_search`), `Alias29RetryProgram.lean:39,71`, `Alias29Attempt.lean:32-41`; and the
loop-side statements use `accU (skipOK ..)`: `Alias29ColumnFamilyExactCut.lean:20` (`judge i t :=
accU (skipOK (layer i)) (layer i) t`, used at lines 23, 36, 54), `Alias29ColumnFamilyCheck.lean:23,30`.
`fullUP` itself appears only in the ColumnFamily lemmas (`Congruent:51`, `Success:44`, `Unfailed:25`,
`ExactCut`) and in Uniform2752 files; no file states `fullUP c (judgeAll ..) ..` for an image. -/

set_option autoImplicit false

namespace Uniform2752.LoopJudge

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
open Uniform2752.Loop2752

/-- The loop run is `fullUP` with the judge `judgeAll l t`: the judge is the parameter `A` of `fullUP`. -/
theorem fullUP2752_judge (c : Ctx) (l t : ℕ) (tr : Tr) (k : ℕ) :
    fullUP2752 c l t tr k = fullUP c (Uniform2752.JudgeAll.judgeAll l t) tr k := by
  rfl

/-- The `LoopModel` of `OracleLemma` is the one `search_link_judgeAll` takes. -/
theorem oracle_supplies_model {l c : ℕ} {p : ℚ} (h : OracleLemma l c p) :
    Uniform2752.Draft.LoopModel l c p := h

/-- The `miss_le` field, the part of `OracleLemma` that carries content (`fresh : True`). -/
theorem oracle_miss_le {l c : ℕ} {p : ℚ} (h : OracleLemma l c p) :
    p ≤ Uniform2753.CountScreen.Rates.loss l +
      Uniform2753.CountScreen.missFraction (Finset.range (2 ^ 144))
        (Uniform2752.CountScreen.selectedDraws (Uniform2752.CountScreen.layer l)
          (Uniform2752.CountScreen.newCT l) c) (Uniform2752.CountScreen.data l).offers +
      Uniform2753.CountScreen.missFraction
        (Uniform2752.CountScreen.allDraws (Uniform2752.CountScreen.layer l)
          (Uniform2752.CountScreen.newCT l) c)
        (Uniform2752.CountScreen.selectedDraws (Uniform2752.CountScreen.layer l)
          (Uniform2752.CountScreen.newCT l) c) 14 :=
  h.miss_le

/-- The bound for the loop actually run, `fullUP2752` (judge `judgeAll`). Uses `OracleLemma` and
`AttemptUnion`; `search_link_judgeAll` turns the `miss_le` of the former into the final inequality. -/
theorem loop_judge_bound {l c : ℕ} (hl : l < 4) (hc : c < Uniform2752.CountScreen.newCT l)
    {slots : ℕ} {attempt total : ℚ}
    (hO : OracleLemma l c attempt) (hA : AttemptUnion slots attempt total) :
    total ≤ (slots : ℚ) *
      (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l) :=
  loop2752_bound hl hc hO hA

/-- The same with `OffersCount`: the loop run (`fullUP2752 c l t tr k`) is the first phase with
`(data l).offers` offers and the judge `judgeAll l t`, and the bound holds. The two conjuncts are
unlinked: the judge target `t` of the loop and the carry `c` of `OracleLemma` are independent
variables, and no hypothesis asks `t = c`; this statement is two facts side by side, not one
statement about a single loop run with carry `c`. -/
theorem loop_judge_offers {l c : ℕ} (hl : l < 4) (hc : c < Uniform2752.CountScreen.newCT l)
    {slots : ℕ} {attempt total : ℚ} {tr : Tr}
    (hN : OffersCount l tr) (hO : OracleLemma l c attempt) (hA : AttemptUnion slots attempt total)
    (cx : Ctx) (t k : ℕ) :
    (∃ (b : ℕ) (tl tr' : Tr), fullUP cx (Uniform2752.JudgeAll.judgeAll l t) tr k =
      tryP cx (Uniform2752.JudgeAll.judgeAll l t) b tl tr' k (tl.cap + tr'.cap + 1)
        (Uniform2752.CountScreen.data l).offers SKIP_K ⟨PSt.init tl, PSt.init tr', 0, []⟩) ∧
    total ≤ (slots : ℚ) *
      (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l) :=
  ⟨fullUP2752_offers hN cx t k, loop_judge_bound hl hc hO hA⟩

#print axioms fullUP2752_judge
#print axioms oracle_supplies_model
#print axioms oracle_miss_le
#print axioms loop_judge_bound
#print axioms loop_judge_offers
end Uniform2752.LoopJudge
