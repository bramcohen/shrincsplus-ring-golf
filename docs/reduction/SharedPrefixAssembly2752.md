# CERT.3.2.7.0 — assemble the individual shared price

Paper specialization of SignLogCapMomentReplay2752 at b8c7e4d29.
Numerical constants measured there and in Uniform2752SignSheet15 at
b3a4551ff4. Exact algebra below. This gives the assembly conditional
on the stage inputs of tail_concrete. It does not assume the desired
shared price or a fresh-stage bound on a coarser event.

## Entry and transcript

Use keyedView tree0 top and keyedView mark0 top in msgTrace t.
Fix i below 2^25, j, a class c of kap i and s : Fin 3. Take
X = D → BitVec 256 and R = blockRate BUDGET_SIGN. Use cut_hq,
cut_hb, cut_hmark and cut_hfs with the counted parts in
hshared_kind_concrete. Put

    r0 g = (kap i g = c ∧ t.live i g = some j ∧
            t.kind i g = .shared ∧ stratAt i (m,g) = s)
    Ev g = (kap i g = c ∧ ∃ w, PhysSelect.kind (markC i j c)
            (fsC i j c) (g (q₀ i j c)) = .shared s.val w)
    V g = (t.live (i+1) g).elim 1 p.value.

The first conclusion of hshared_kind_concrete proves r0 → Ev.
The other two are precisely the fee and prefix inequalities.
Use prefCost and tailCost at **stratAt i (m,g)** for the arguments
not indexed by s. Within r0 rewrite that index to s.

Use the runC, obsC, e0C and StopC of Tail with this r0 and st = s.
Write O g for their Chain.stageObs at stage zero. Choose

    T_pref = Set X
    τ_pref i j c s g = {y | O y = O g}.

The set type has a classical Fintype since X is finite. The observation
type itself includes a function on naturals and needs no Fintype.
The event above is fixed before evaluating O, so the inclusion of
r0 in ctxOf is not circular. A class with no r0 points contributes
zero on the left, including an unrealized class set.

## Tail coefficients

The prefix ends after layerOf s or at an earlier stop. The remaining
stage order in sheet indices is s.val down through zero, including
owner last. Use N = s.val + 1 and stage index s.val - n for n < N.
Let v = nextValAt quotes15 j, Yout = priceQ terminalBlocks and
zbar = widthPrice, all cast to real. Choose zmax as the largest
priceQ (widthBlocks w). max_widthPrice_le_six_fifths gives the cap.
For the owner write A0 and F0 for the coefficients **per unit of
width price**, so that zbar times these gives stageA 0 and stageF 0.
Use the ordinary and exceptional terms together in A0. Set

    a₀ = A0 * Yout + F0 * v,    b₀' = 0
    aₖ = stageA k * aₖ₋₁
    bₖ' = stageA k * bₖ₋₁' + stageF k * v    (k = 1,2).

These are s_aff and u_aff at index s. They are nonnegative.
For tail_concrete take A n,f n as the corresponding sheet stage
coefficients for positive stage indices and zmax*A0,zmax*F0 at
owner, zero beyond N. At owner a bound for its actual width implies
this one by monotonicity (partition by width if needed). By back_lt
and the terminal branch, Chain.back N A f v Yout 0 equals
a_s*zmax + b_s'. The same recursion at zbar gives y0At, y1At or
y2At exactly. Do not multiply the HT failure terms by zmax.

## Application

Apply tail_concrete with hlive the second projection from r0,
hV0 by cases on the next live level, and the physical closing,
failure continuation, per-stage pass and failure and terminal bounds.
Use its conclusion for hchain of htail_concrete with Ev as above
and hYb by the recursion equality. For each d : Set X this gives
the desired htail_fiber. To compare integrands first split on the
set equality, then r0. In the positive branch rewrite stratAt by
r0 and use tailCost_eq. Both other branches vanish. No division
by an event probability is needed.

Apply hshared_s_of_prefix with these data and u ≥ R. The resulting
prefactor is R^b₀ times u times sharedPrefixPrice s times
(a_s*zmax + b_s'). The three hard prefix exponents are respectively
6181915, 4311504 and 2100739 by adding the suffixes of
(1870411,2210765,2100739). The single scan block is paid by u.
For the final sum use sharedPrefixPrice_eq_prod and bound each
factor by its corresponding hardPrice before using repeatsAt.
The factor 6/5 is applied once by the outer affine cap.

Gaps for an unconditional application are the concrete counted
parts, stage comparisons on these exact stopped fibers, the closing
and output costs and the sheet-to-block price bounds. The local
assembly uses no global unread statement. For replay_of_unread
retain the live-witness restriction of cut_hinv as described in
SignLogCapMomentCutClass2752.
