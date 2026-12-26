import Uniform2752FinalPWindowOffset
import Uniform2752MomentOffsetAdd

/-! Statement and proofs; built by the lead before landing.

Module 2 of the additive chain. ADAPTED from `Draw2754P.windowOffset` and `windowOffset_5713`
(Uniform2752FinalPWindowOffset.lean, on main), using `measuredOffsetAdd` (Uniform2752MomentOffsetAdd.lean)
in place of `measuredOffset`. Namespace `Short2755.Primary.RootGame.Alias29.Draw2754P`, for a scan point
`P : DigestP.Point` (`P.K = 29*P.h`). `availableOff` and `ValidAtOff` are NOT restated: `availableOff` is imported unchanged.

Changes against `windowOffset`: the data `f` and `L`, and the hypotheses `hf0`, `hF` and `billL`, are replaced by a
scalar `F : ℚ` and the additive hypothesis
`hA : diagonal μ (lit (cutoff P) x)/(4*((cutoff P)/2^127)) ≤ r*(F*L)/(10^6*2^127)` (with `L : ℚ` kept as data, as in
`availableOff`). `F` plays the role `f` had in `availableOff` (its last summand is `F*(cutoff P/dOff-1)*(r*L)/10^6`).
No sign condition on `F` is needed: `hdb` alone gives `cutoff P/dOff - 1 >= 0`, used inside `measuredOffsetAdd`, and the
last term of `availableOff` equals `(cutoff P/dOff - 1)*A*2^127` for `A := r*(F*L)/(10^6*2^127)` by a ring identity
(`ident`, closed by `ring`). `regular`, `heavyB`, `limit` (`poolCost`) and the closing `linarith` are as in `windowOffset`.
Conclusion: `μ.ev mx <= Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127`.

Why `hf`/`hF'` is gone (A26): the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false when the law puts all
mass on loads <= 2b (rest = 0, bill > 0), and `Mixture.covers` gives no lower bound on `rest`; the additive diagonal
bound needs none.

Constants that became functions of `P`: as in `windowOffset` (`cutoff P`, `meanCap P`). Literals unchanged: `2^127`,
`10^6`, `Alt131.c`, and in the 5713 instance `22451`, `3200`, `40000`.

Named hypotheses and 5713 status: (a) proved at K = 5713 by existing lemmas: `h1 : 1 <= r` (from `windowSchedule` with
`meanCapEnds_5713`), `InScan5713 P`; (b) data supplied by the consumer: `dOff`, `F`, `L`, `hdPos`, `hA` (the additive
diagonal bound; to be produced by the fromDraws step; its integrand cut(b,x)^2/(4b) is nonnegative); (c) open scan-range
fact no existing lemma proves at 5713: `hdb : dOff <= cutoff P`.

CONSUMERS NOT YET APPLICABLE: as in `windowOffset`, `Funded.ValidAt` etc. are written against `Draw2754P.available`.

Joint satisfiability: `dOff = cutoff P` gives `0 < dOff <= cutoff P` (`cutoff_pos`), and `hA` holds with `A := ` the
diagonal itself (`measuredOffsetAdd_self`), i.e. for `r*(F*L)/(10^6*2^127)` taken as the diagonal term. -/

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

theorem windowOffsetAdd {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h1 : 1 ≤ r)
    {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (hA : diagonal μ (lit (cutoff P) x)/(4*((cutoff P)/2^127)) ≤ r*(F*L)/(10^6*2^127))
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*lin/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  have limit := poolCost (heavy := heavy) h1 total hd
  have bound : μ.ev (sumAt x) ≤ meanCap P lin r := mean.trans (le_max_right _ _)
  have ident : (cutoff P/dOff - 1) * (r*(F*L)/(10^6*2^127)) =
      F*(cutoff P/dOff - 1)*(r*L)/10^6/2^127 := by ring
  apply (measuredOffsetAdd μ x (cutoff P) dOff (cutoff_pos P) hdPos hdb _ hA nn (meanCap P lin r) bound joint
    mx other z point).trans
  unfold availableOff
  linarith only [regular,heavyB,limit,ident]

/-- The `K = 5713` instance, at the old parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`. -/
theorem windowOffsetAdd_5713 {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P) (dOff F L : ℚ)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    {a d : ℚ} (total : a+d ≤ 22451) (hd : d ≤ 3200)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (hA : diagonal μ (lit (cutoff P) x)/(4*((cutoff P)/2^127)) ≤ r*(F*L)/(10^6*2^127))
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + availableOff P dOff F L 22451 3200 40000 w r/2^127 :=
  windowOffsetAdd P 22451 3200 40000 dOff F L μ x (windowSchedule meanCapEnds_5713 P hK w r h).1 total hd hdPos hdb hA
    nn mean joint mx other z point regular heavyB

#print axioms windowOffsetAdd
#print axioms windowOffsetAdd_5713
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
