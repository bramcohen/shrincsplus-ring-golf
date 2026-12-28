# A common bound on terminal mass

## Approach

In the [invoice replay](LateDirectInvoiceCache.md), use a common
upper bound on the sum of a terminal rate column when j = k+d ≥ 9.
For each date take the largest pooled price at (s,min(n,j+r)−s)
over 0 ≤ s ≤ j, with r the number of noncentral active positions.
Keep this maximum separate for each j and r. Retain the actual
diagonal coefficient for each parent. Use the same bound on the
sum for all four dates, including the last one.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_mass.py`.
The [script](scripts/late_direct_mass.py) compares all 3,120 large
columns with the formula using the original integer rates. This
removes a further 38,990 pooled entries over fourth-date reuse.
The old rate size printed by the imported replay is before this
saving. At 21 bits per entry the reduced payload is 655,374 hex
digits, with the ceiling applied to the entire payload.

All 66 openings pass with a minimum margin of 1,191 ppm at load
20. High direct uses 671,987,126 ticks. With the same other three
charges the total is 1,162,720,679, leaving 36,850,265 ticks.
The page and invoice slot counts are unchanged. The revised estimate
is 3,823,957 hex digits including all original headers. This excludes
source overhead and requires regenerating the rate banks.

## Math for the proof

Put W = 16R where R = 2025. Let i be the incoming bit as an
integer. An upper bound on the sum over both flags, all counts
and all splits weighted by the binomial coefficient is

    M(i,k,d) = 32 W^(k+1) Σ_h choose(4,h) fall(d,2h)
                              (20 W²)^h (16 W)^(d−2h),

where i ≤ h ≤ min(3+i, floor(d/2)) and fall is the falling
factorial. This is an integer formula. No rounding is needed.

Use the expansion in `short` in
[the rate calculation](scripts/Uniform2754WorkerThreeLateRates.py).
Bound each signed coefficient by the sum of its positive terms,
then enlarge the bound to count both signs positively. Summing
coefficients amounts to evaluating each pair at one. The result
has no contribution beyond s = k+d since a term with h reserved
slots has total degree at most k+d−2h+h.

* For each starting position the powers of two in the two parts
  of a span sum to at most 16 by a geometric sum. A cumulative
  alphabet count is at most R, so the center and every such span
  have mass at most W. Each offer has mass at most W+W+2W = 4W,
  including both extra summands. Their sum is at most 16W.
  Each reserved factor has mass at most 5W.
* The first bit of a mask is i. With h set bits there are at most
  choose(4,h) masks and i ≤ h ≤ 3+i. Its output flag is fixed.
  The auxiliary mask contains the prescribed ending bit, so there
  are at most eight choices. The weights of the alphabet classes
  sum to R. Including the external factor 16 and at most 4 for
  the empty mask gives at most 32W before the h factors of
  64R = 4W. Each of these combines with a reserved factor to give
  at most 20 W².
* Fix a mask and write a and b for the two required counts, with
  a+b = 2h. For split e one needs e ≥ a and d−e ≥ b. Otherwise
  the falling factorial vanishes. For an allowed split,

      choose(d,e) fall(e,a) fall(d−e,b)
        = fall(d,a+b) choose(d−a−b,e−a).

  The binomial theorem on the two offer sums therefore gives at
  most fall(d,2h) (16W)^(d−2h). For d < 2h no split contributes.
  Multiplying by the center power and the preceding bounds proves
  the formula.

Finally all original rates are nonnegative. Each price can first
be replaced by its maximum over s, and the sum of the rates by M.
Multiply by the unchanged nonnegative weight and sum over degrees.
This argument needs the rate expansion for the original columns,
before compacting and rounding the banks. The Python comparison
checks that numerical inequality independently of the expansion
argument. The connection to the Lean rate definitions remains open.
