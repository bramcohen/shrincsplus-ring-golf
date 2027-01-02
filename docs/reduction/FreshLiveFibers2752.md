# From live width bounds to the full fresh part (RL-02, CERT.3.2.ASM)

At bundle 9cbdea0b8d take D finite, X = D → BitVec 256, any fee,
live and kind functions, and t = ⟨fee,live,kind,sheetInner sheet15Flow
fee live⟩. This is the sheet_trace used by price_of_sheet at sheet15Flow.
Fix i and j. The goal of hfresh_full is exactly

    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j.

Let τ : X → T for any finite T. For each c with a live witness
(τ g = c and live i g = some j), take scan coordinate q, current
fee b, mark mk and list fs. These data need only exist on such
classes. Require all g in the class to have the same live level and
current fee. Membership in that class is invariant in both directions
under any update at q. Assume the hfresh_w_concrete conclusion for
each width w with these data, τ, c and widthOf. Its LHS is the mean
next quote restricted to this class, level, fresh and width w. Its
RHS is R^b rate15 Y(w) times the probability of class membership
and PhysSelect.kind mk fs (g q) = .fresh w. Here R is blockRate
BUDGET_SIGN and Y(w) = freshSlope j * zWidth w + freshOffset j.

Use expect_le_of_fibers to sum the following unnormalized class
inequalities. An empty or nonlive class contributes zero to both
sides. In particular no invariant is needed there. This relaxes
fresh_of_fibers, whose uniform update premise is too strong for
cut_hinv. For example a dead singleton class of a one-coordinate
table is not closed under changing its sole answer.

On a live class split the fresh next quote by the three widths.
Apply the assumed bounds and fiber_fresh_le with the class update
equivalence. The nonnegative factors follow from blockRate_one,
blockRate_lt_rate15 and freshAff_nonneg. This gives at most

    R^b Pr[τ = c] rate15 acceptance ∑ w, ρ(w) Y(w).

The first two factors equal this class's contribution to weight by
live and fee constancy. Use width_affine_mean with widthRho_sum to
replace the sum by freshSlope j times the weighted mean of zWidth,
plus freshOffset j. After summing over classes, sheet15Flow_hinner
bounds the result by the stated RHS. There is no division by a
class probability or need for a positive mass assumption.

This proves the full fresh inequality conditional on the live
class data and per-width stage bounds. It does not establish the
stage couplings or identify the concrete transcript with the richer
cut class. They must be checked on the same partition.
