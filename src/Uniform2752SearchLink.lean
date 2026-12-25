import Uniform2752Search
import Alias29ColumnFamilyExactCut

/-! Built in isolation before landing. Checklist 1.3a `search_bound` link.
Model proved on main: `Uniform2752.CountScreen.search_bound` bounds
  Uniform2753.CountScreen.Rates.loss l + missFraction (range (2^144)) ok offers + missFraction all ok 14 <= share/10^4/2^bits l
for independent uniform 144-bit draws, `ok = selectedDraws (Uniform2752.CountScreen.layer l) (newCT l) c` (screened ranks),
`all = allDraws ...`. The actual loop is `Alias29.Images.FieldTree.Sr.fullUP c A t k` (Alias29SrSpec:330),
via `offP` (offers `n`, refusals `j = SKIP_K`), with judge `A = accU (skipOK l) l t`
(Alias29JointWord:99); `ColumnFamilyCheck.ok_iff/refused_iff` already turn `A.ok/A.bad` into
`gate l t (ranks l)` / `offer i t v ∧ ¬gate` for the OLD (435/396, skipOK) ranks.
The link below is stated in hypothesis form; gaps are named. -/

set_option autoImplicit false

namespace Uniform2752.Draft
open Uniform2752.CountScreen Uniform2753.CountScreen
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr

/-- (L1) Decoder step: on a 256-bit answer `a`, `decodeHWots` reads the low 144 bits `x`, accepts iff
`x < K_HIT_144 * htCarryT l * N_HTX l`, rank `x % N_HTX l`, carry `x / N_HTX l % htCarryT l`.
Hypothesis form: for the 2,752 constants the judge's accepted set is the image of `selectedDraws`. -/
structure DecoderLink (l c : ℕ) (A : Judge) : Prop where
  /-- accepted answers = answers whose low 144 bits lie in `selectedDraws` -/
  ok_eq : ∀ a : BitVec 256,
    A.ok a = true ↔ (hWotsX a) ∈ selectedDraws (Uniform2752.CountScreen.layer l) (newCT l) c
  /-- refused (counted) answers = in `allDraws` but not `selectedDraws` -/
  bad_eq : ∀ a : BitVec 256,
    A.bad a = true ↔ (hWotsX a) ∈ allDraws (Uniform2752.CountScreen.layer l) (newCT l) c \ selectedDraws (Uniform2752.CountScreen.layer l) (newCT l) c

/-- (L2) Rank predicate: the signer's rank filter equals `goodRanks` of the proved unranking.
This is where `skipOK` (≤2 tops AND 3-chain `FoldOK`) must be replaced/related to `Screened`
(≤2 starts AND 9-chain `Covers`, HT3 cut). It is NOT true for the current `skipOK`
(script: counts differ at all four layers). So the 2,752 signer must use the Screened judge. -/
def RankLink (l : ℕ) (accepts : ℕ → Prop) : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer l).words.card, accepts r ↔ (Uniform2752.CountScreen.layer l).Screened (unrank (Uniform2752.CountScreen.layer l) r)

/-- (L3) Independence model: the answers returned for the `n` offers of one `offP` run and the
`14`-refusal run are distinct fresh random-oracle queries (no repeats: each offered pair is a new
`ask`), so over uniform `Hash` the answers are independent uniform; the loop fails only if
all `offers` fresh answers miss `ok` (first term) or the refusal budget exhausts (second term).
Hypothesis form, to be proved on `fullUP`: `fail_prob` is the probability over a random oracle that
`evalWithAnswerFn h (fullUP c A t k) = none` restricted to the good-tree event of `failSpace`. -/
structure LoopModel (l c : ℕ) (fail_prob : ℚ) : Prop where
  fresh : True   -- placeholder: queries of offP are pairwise distinct (`pairsP` / `newI` give distinct pairs)
  miss_le : fail_prob ≤
    Uniform2753.CountScreen.Rates.loss l + missFraction (Finset.range (2^144)) (selectedDraws (Uniform2752.CountScreen.layer l) (newCT l) c) (data l).offers +
      missFraction (allDraws (Uniform2752.CountScreen.layer l) (newCT l) c) (selectedDraws (Uniform2752.CountScreen.layer l) (newCT l) c) 14

/-- The link: from the independent-draw model to the loop failure probability. -/
theorem search_link {l c : ℕ} (hl : l < 4) (hc : c < newCT l) {fail_prob : ℚ}
    (model : LoopModel l c fail_prob) :
    fail_prob ≤ ((data l).share / 10000 : ℚ) / 2 ^ Uniform2753.CountScreen.Rates.bits l :=
  model.miss_le.trans (search_bound hl hc)

/-! Remaining work to make this non-hypothetical:
(a) Replace `skipOK l` in `Alias29JointWord`/`ColumnFamilyCheck.ranks` for 2,752 by the `Screened` test,
    and re-prove `ok_iff`/`refused_iff` at `N_HTX l = (Uniform2752.CountScreen.layer l).words.card` (436/396/434/397: 
    `Uniform2753Bridge.newNX`) and `Pre.htCarryT l = newCT l`.
(b) `fullUP` uses `SKIP_K` refusals; the model uses 14: show `SKIP_K = 14`.
(c) `offers`: `(data l).offers` vs the loop's `n` (u_offer); `tryP` rounds `(tl.cap+tr.cap+1)`.
(d) A conditional-probability lemma over the random oracle for `evalWithAnswerFn h (offP ...)`
    (existing: `SearchP.unfailed`, `Alias29ColumnFamilyExactCut.not_found` give the deterministic
    direction `miss -> failSpace`; the probability bound for `failSpace` is `lost ... = true`
    count in `Alias29ColumnFamilyBounds`).
(e) SignCounter*: the counters (`x18` index, `x19` limit, `x20` used) bound the NUMBER of attempts
    (slots <= 2^25 attempts, 26 slots), independent of the offer loop; the link to the
    search is that each attempt runs one `fullUP` per layer with fresh `ctrL`. Statement:
    `Tail.paths` gives Segment/Path per visit; the attempt-failure probability above multiplies
    over <= slots attempts (union bound). -/

#print axioms search_link
end Uniform2752.Draft
