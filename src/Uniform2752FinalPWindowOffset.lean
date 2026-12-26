import Uniform2752FinalPWindowSched
import Uniform2752MomentOffset

/-! Statement and proofs; built by the lead before landing.

Module 1 of the window-twin chain. NO old counterpart exists: the offset design is new. It is ADAPTED from the landed
`Draw2754P.window` (Uniform2752FinalPWindowSched.lean, theorem `window`) and `Draw2754P.available`
(Uniform2754HeaderPWindows.lean:17-18), using `measuredOffset` (Uniform2752MomentOffset.lean) in place of `measured`.
Namespace `Short2755.Primary.RootGame.Alias29.Draw2754P`, for a scan point `P : DigestP.Point` (`P.K = 29*P.h`).

* `availableOff P dOff f L cap heavy lin w r`: `available P cap heavy lin w r` with exactly two changes: `shift (cutoff P)`
  became `shift dOff`, and the summand `f*(cutoff P/dOff - 1)*(r*L)/10^6` (= `(kappa-1)*r*L/10^6`) is added,
  where `kappa = 1 + f*(cutoff P/dOff - 1)`.
* `windowOffset`: twin of `window`. New data `dOff f L : ℚ` (`dOff` is the majorize offset, not the ledger `d`). `regular` is
  UNCHANGED; the new hypotheses are `hdPos : 0 < dOff`, `hdb : dOff <= cutoff P`, `hf0 : 0 <= f`, `hF : (1-f)*ev(bill (cutoff P) x)/2^127
  <= ev(Moment.rest (cutoff P) x)` and `billL : ev(bill (cutoff P) x) <= r*L/10^6` (the form that follows in `fromDraws`
  from `mix.ordinary`, `g.rescale`, `bill_scale` and `hr`, like the existing step (i)). Conclusion
  `ev mx <= Alt131.c + availableOff P dOff f L cap heavy lin w r/2^127`.
  Proof: copy of `window`: `measuredOffset` instead of `measured`, then
  `kappa*bill + z = (bill + z) + (kappa-1)*bill <= r*a/10^6 + (kappa-1)*r*L/10^6` from `regular`, `billL` and
  `kappa-1 = f*(cutoff/dOff - 1) >= 0` (`one_le_div`), closed by `linarith`.
* `windowOffset_5713`: the `K = 5713` instance (`InScan5713`, `meanCapEnds_5713`): cap = 22451, heavy = 3200, lin = 40000,
  with `h1` obtained from `windowSchedule` as in `window_5713`.
* `windowOffset_full` (f = 1) is NOT given: it does not fall out in two lines (it needs `0 <= ev rest` for `hF`; use
  `measuredOffsetFull` directly in the later module if wanted).

Constants that became functions of `P`: as in `window` (`cutoff P`, `meanCap P`). Literals unchanged: `2^127`, `10^6`,
`Alt131.c`, and the 5713 parameters `22451`, `3200`, `40000`.

Named hypotheses and 5713 status: (a) proved at K = 5713 by existing lemmas: `h1 : 1 <= r` (from `windowSchedule` with
`meanCapEnds_5713`), `InScan5713 P`; (b) data of the window supplied by the consumer, not a K fact: `dOff`, `f`, `L`, `billL`
(`billL` is to be produced by `fromDraws`), `hdPos`, `hf0`; (c) open scan-range facts that no existing lemma proves at 5713:
`hdb : dOff <= cutoff P` and `hF` (the latter is a per-window measure inequality, like `heavyB`).

CONSUMERS NOT YET APPLICABLE: `Funded.ValidAt`, `Funded.risk/x/v/costAt` and `CellChoice.PrefixP.funded2754`
(Uniform2752FinalPFunded.lean) are written against `Draw2754P.available`, so they do not accept `availableOff`. A later
module must provide the funding check (`ValidAt`-style nine-row numeric check) for `availableOff`; not attempted here.

Joint satisfiability: `dOff = cutoff P` gives `0 < dOff <= cutoff P` (`cutoff_pos`), `f = 1` gives `0 <= f` and `hF` (as
`0 <= ev(Moment.rest ..)`), and `billL` holds for `L := 10^6*ev(bill ..)/r` (`r >= 1`), so the hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
  (InScan5713 meanCapEnds_5713)
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

def availableOff (P : _root_.Alias29.U2754.DigestP.Point) (dOff f L cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
  pooled cap heavy r + shift dOff (meanCap P lin r) + Cap.F w * 2^127 + f*(cutoff P/dOff - 1)*(r*L)/10^6

theorem windowOffset {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff f L : ℚ)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h1 : 1 ≤ r)
    {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P) (hf0 : 0 ≤ f)
    (hF : (1 - f) * μ.ev (bill (cutoff P) x) / 2^127 ≤ μ.ev (Moment.rest (cutoff P) x))
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*lin/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (billL : μ.ev (bill (cutoff P) x) ≤ r*L/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + availableOff P dOff f L cap heavy lin w r/2^127 := by
  have limit := poolCost (heavy := heavy) h1 total hd
  have bound : μ.ev (sumAt x) ≤ meanCap P lin r := mean.trans (le_max_right _ _)
  have hk : 0 ≤ f*(cutoff P/dOff - 1) :=
    mul_nonneg hf0 (sub_nonneg.mpr ((one_le_div hdPos).mpr hdb))
  have key := mul_le_mul_of_nonneg_left billL hk
  apply (measuredOffset μ x (cutoff P) dOff (cutoff_pos P) hdPos hdb f hF nn (meanCap P lin r) bound joint
    mx other z point).trans
  unfold availableOff
  linarith only [regular,heavyB,limit,key]

/-- The `K = 5713` instance, at the old parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`. -/
theorem windowOffset_5713 {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P) (dOff f L : ℚ)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    {a d : ℚ} (total : a+d ≤ 22451) (hd : d ≤ 3200)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P) (hf0 : 0 ≤ f)
    (hF : (1 - f) * μ.ev (bill (cutoff P) x) / 2^127 ≤ μ.ev (Moment.rest (cutoff P) x))
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (billL : μ.ev (bill (cutoff P) x) ≤ r*L/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + availableOff P dOff f L 22451 3200 40000 w r/2^127 :=
  windowOffset P 22451 3200 40000 dOff f L μ x (windowSchedule meanCapEnds_5713 P hK w r h).1 total hd hdPos hdb hf0 hF
    nn mean joint mx other z point regular billL heavyB

#print axioms windowOffset
#print axioms windowOffset_5713
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
