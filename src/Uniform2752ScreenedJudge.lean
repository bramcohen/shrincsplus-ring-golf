import Uniform2752SearchLink
import Alias29JointWord

/-! Built in isolation before landing. Checklist 1.3a: the 2,752 loop judge defined with the
`Screened` rule instead of `skipOK`, and `RankLink` restated for it.

The judge has the same shape as the old one, `accU (skipOK l) l t`
(Alias29ColumnFamilyCheck.lean:23), with `skipOK l` replaced by the test
`(Uniform2752.CountScreen.layer l).Screened` on the decoded digit list. The list `v` from
`unrankWots l r` is read as the word `i ↦ v.getD i 0`.

`RankLinkScreened l` says the judge's accepted ranks are exactly the ranks `r < words.card`
whose word `Uniform2752.CountScreen.unrank (layer l) r` is screened. It follows by unfolding
from `OrderAgrees l`: the signer's decoder `unrankWots l` and `Uniform2752.CountScreen.unrank`
(`Rank.decode`) return the same word for every rank below `words.card`. `OrderAgrees l` here is
about the old decoder `Sr.unrankWots`: it is proved for l = 0, 1 (`Uniform2752OrderAgrees`) and
false for l = 2, 3 (signer sums 435/396 against row sums 434/397). The 2,752 decoders and their
agreement are in `OrderAgrees2` (`OrderAgrees2752 2`, `unrankWots2752`), `Unrank3` and `Judge`
(`JudgeAnswer23.OrderAgrees3` via `Judge.orderAgrees3`, `unrankWots3`); `judgeAll` is the judge to use. -/

set_option autoImplicit false

namespace Uniform2752.ScreenedJudge

/-- The digit list read as a word of the 2,752 row at layer `l`. -/
def wordOf (l : ℕ) (v : List ℕ) : (Uniform2752.CountScreen.layer l).Word :=
  fun i => v.getD i.val 0

/-- The screening test on a digit list, as a `Bool` like `skipOK l`. -/
def screenOK (l : ℕ) (v : List ℕ) : Bool :=
  decide ((Uniform2752.CountScreen.layer l).Screened (wordOf l v))

/-- The 2,752 loop judge for layer `l` and carry `t`. -/
def judge (l t : ℕ) : Alias29.Images.FieldTree.Sr.Judge :=
  Alias29.Images.FieldTree.Sr.accU (screenOK l) l t

theorem judge_ok (l t : ℕ) (a : BitVec 256) :
    (judge l t).ok a =
      (Alias29.Images.FieldTree.Sr.decodeHWotsTarget l t a).any (screenOK l) := rfl

theorem judge_bad (l t : ℕ) (a : BitVec 256) :
    (judge l t).bad a =
      (Alias29.Images.FieldTree.Sr.decodeHWotsTarget l t a).any fun ds => !(screenOK l ds) := rfl

/-- The ranks the judge accepts at layer `l`. -/
def accepts (l r : ℕ) : Prop :=
  screenOK l (Alias29.Images.FieldTree.Sr.unrankWots l r) = true

/-- The signer's decoder and the proved unranking give the same word. -/
def OrderAgrees (l : ℕ) : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer l).words.card,
    wordOf l (Alias29.Images.FieldTree.Sr.unrankWots l r) =
      Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r

/-- `RankLink` for the screened judge, as a plain statement about `accepts`. -/
def RankLinkScreened (l : ℕ) : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer l).words.card,
    accepts l r ↔
      (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r)

theorem rankLinkScreened_of_agrees {l : ℕ} (h : OrderAgrees l) : RankLinkScreened l := by
  intro r hr
  unfold accepts screenOK
  rw [decide_eq_true_eq, h r hr]

/-- The same, in the exact shape of `Uniform2752.Draft.RankLink`. -/
theorem rankLink_of_agrees {l : ℕ} (h : OrderAgrees l) :
    Uniform2752.Draft.RankLink l (accepts l) :=
  rankLinkScreened_of_agrees h

#print axioms judge_ok
#print axioms judge_bad
#print axioms rankLinkScreened_of_agrees
#print axioms rankLink_of_agrees
end Uniform2752.ScreenedJudge
