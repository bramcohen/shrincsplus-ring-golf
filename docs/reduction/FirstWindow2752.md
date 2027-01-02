# One First comparison for low and high loads

This route targets the additional Low and Joint proof bodies still
present after the five provider substitutions. The objective is to
reuse the Heavy First argument for the four retained dates as well
as the interior sum. This note supplies the physical window, choice
and recomposition arguments. The numerical row supplier is open.

## Window certificate

Set q between 3 and 45. Take z = cap(max(28,q)). For q below 28
the proof of Wave.valid 28 cap28 gives Wave.valid q cap28. At n=0
use transitivity. At positive n the jump tests are unchanged and
q times the nonnegative work decreases. Compute the two cyclic
words and scans at q itself. Use bookCaps_caps with this valid
proof and witnessed scans to obtain Wave.Caps p K for each p.

For j<36 and 2≤h≤6 write r=min(h,36−j) and

    A(q,j,h) = (K(j+10+r) + q(2^r−1)) 2^(h−r).

Take C(h) as a bound on A throughout the applicable date set.
For q≥29 use FirstBooks.C q. For q≤28 use two vectors.

* For dates 1 through 27 the original capsOf q K suffice, since
  r=h and the maximum includes j. Omit this band when q=3.
* For 28 through 31 use the maximum of A over just those four
  dates. At j=31,h=6 use twice the depth-five expression. This
  reads K(46), never K(47).

**Counterexample to extending the old cap unchanged.** With q=18,
j=28 and h=2, the old cap is 119+54=173 while K(40)+54=174.
At q=3 the height-two shortfall is 31. Using a single maximum over
all 32 dates would increase some earlier prices unnecessarily.

The script FirstWindow2752.py under docs/reduction/scripts checks the
words against the pinned historical source, evaluates the cyclic
scan tests and checks the inequalities above. Run python3 -I -B
with assertions enabled. Its stdout SHA-256 is
6f342a0a68bc9fea74dfc276dbeebc195a2274fadf097f1a2c00c6fee1a28363.
The first five caps follow q and the first date limit. The extra
five are for the four retained dates only.

## Lean boundary for the shared witness

Generalize LargeFirstRoute.deep_route by replacing lo and hi
with K C : ℕ → ℕ, known : Wave.Caps (Event.tapes k a) K and
fit : fitsWindow K C q j. In the conclusion use windowDemand C.
Keep hj : j < 36. This is sufficient for every legal n,c in that
conclusion, even when q<29.

Indeed, absence of Immediate and the joined alternative of deepAt
give Joined for the first sibling. Absence of Visited follows from
the same failed slot. Large.route for that sibling supplies the
enumerated route xs, inclusion in the physical pool, equality of
coverage and its triple test. Rewrite q in fit using Fintype.card_fin.
Apply window_choices at xs.toFinset with the given budget and legal
length. For every nodup occupied marker list, pick_labels applied
to the route inclusion gives the assignment, then assignments_ge
pays one. The old proof uses its two load bounds only to instantiate
FirstBooks.verified here. None of this changes the actual bucket.

Parameterize Plan.budget, requiredCells and firstPlan by C. Keep
the existing legal-length proof. In branch_cover all route prices
are nonnegative. On a successful draw retain the summand for xs in
its own Boolean branch and use the preceding result. Sum as in
band_sum using MiddleBand.partition. The plan may depend on e,j,b
since the argument applies to every legal plan on that branch.
The triple exclusion by unsupported does not use the load bounds.
For the four additional dates retain the nontriple guard increment
of three units for n=44−j in 13..16 from Large §3, in addition to
the compulsory exit already in EarlyArcs. This is a requirement on
the numerical continuation, not a proof of its quoted prices.

## One spill and one ledger entry

Put D(q) = Ico 1 32 for 4≤q≤28 and D(3) = Ico 28 32.
Write W for LargePort.W and A for MiddleBand.allowed (physical k q).
Suppose p(k,q) bounds

    W k q * ((∑ j ∈ D(q), prob q (fun a r =>
      deepAt j k q a r ∧ A a r)) + spillS (Event.width k) q).

Apply deep_band_split at D(q) and plain_spill (physical_counts k q).
This is exactly the proof of early_unrestricted with the range
changed. It pays the union of bad draws once because two distinct
first dates cannot occur together. The scheduled part can therefore
use separate windows without separate spills. At q≥29 leave all
Heavy bands and their existing spill convention unchanged.

Let B be the sum of these p over k and q=3..28, divided by 2^20.
Expand cost exactRows and retainedAt and commute the finite sums.
The served guard selects dates 1..27 at q≥4 and retainedAt selects
28..31 at q≥3. The factors commonPrice and unitCap give precisely
W/2^20 including the factor 10^6. Thus

    totalCost exactRows + (∑ i : Fin 26, retainedAt i) ≤ B.

Apply hM1_of_balance with J = totalCost exactRows and
F = B−J−123/1000. Its retain premise follows by subtraction and
the joint premise is reflexivity. At L=1144 it suffices that
B≤3567.623. This step requires no separate fixed F and J.
A tighter test preserving their old combined price is
B≤1136.123+2530580843/2^20. Use hM1 directly in the consumer.
LowInputs.rows and LowInputs.terminal do not follow separately.

## Limits

The existing Heavy quotation theorem has the hard premise 29≤q.
Only the physical comparison above has been generalized here.
A common numerical majorant must still handle q=3, the altered
caps, ordinary nonterminal charges, flagged guard, and all end
positions. A failed row sum rules out the proposed price. Importing
the old guide, history ledger or joint data can also exhaust the
size gain. No unconditional byte saving or Lean build is claimed.
