# Generate the eight route weight certificates backwards

S at cae8a714ff, Alias29PinWeightData. Keep the existing
Alias29PinWeight.check, routeMass and Alias29PinCounts.countBound.
Only replace the eight hexadecimal inputs to check1 through check8.
The old declarations occupy 21716 B in a 22888 B file.

## Construction

Fix h in 1…8 and put N = 2^h, B = 2^24. For 0 ≤ r < N,
0 ≤ i < h, let u be endpoint h r i. Write d = 2^(h−i−1)
and x = floor((r+d)/(2d)). By Euclidean division,

    (2x−1)d ≤ r < (2x+1)d.

Clipping on the right at N preserves the strict upper bound
on r. Hence r < u ≤ N. In particular this holds even for
the entries for which the preceding transition was illegal.

Use a descending fold of List.range N in reverse order with
initial accumulator Z = 0. At r set

    w(r,i) = denom                           if u = N
             (mass h Z r u h + 3) / 4         otherwise
    row    = Σ i < h, w(r,i) << (24*i)
    next   = Z + (row << (24*h*r)).

Use natural division and the original signed endpoint, mass
and legal definitions. In particular the previous position for
the mass call is r, not the left edge of tile h r i.

The invariant before row r is that all rows above r are final
and all positions through r are zero. Each mass call reads
only final positions by r < u. When all new entries are below B,
the addition writes exactly their digits and preserves later
rows. This proves the invariant by descending induction, and
the division rule gives mass ≤ 4*w. At u=N the terminal
requirement is equality to denom. Thus every internal safe test
holds. Check the digit bound explicitly in the diagnostic run.
The initial obligation is separate, namely mass h Z (−1) 0 h
≤ 4*280000. It does not follow from the internal tests alone.

This is also the componentwise least feasible weight vector
among the packed inputs satisfying the internal tests. At a
terminal endpoint every alternative must pay at least denom.
Otherwise the same legal subset is summed, with alternative
entries at least the constructed ones by induction, and rounding
up after division by four is monotone. This argument does not
assume that a route exists for every tested digit.

## Exact pilot and trust boundary

I read the eight hexadecimal literals and recomputed all 3586
digits using the displayed recurrence. All eight packed integers
agreed exactly, including their high digits. The maximum entry
was 1048576. The initial masses in increasing height order were

    262144 458752 610304 734544 840862 934989 1020682 1100583

so even the maximum has 19417 units of margin below 1120000.
Keep 280000 unchanged in the theorem. For independent reproduction,
extract the digit at j by shifting right 24*j and reducing modulo
B. For the inner mass sum include digit h*u+j precisely when

    r < max(0,(2*y−1)*e) ≤ u < min(N,(2*y+1)*e),

where e = 2^(h−j−1) and y = floor((u+e)/(2*e)).

Use the existing eval% approach of Alias29Diff2 at 315d20a4c
to materialize each packed natural once during elaboration.
Keep the original kernel decisions on those naturals verbatim.
No correctness assumption about the generator or digest is
needed. If the generator returns a different certificate the
same tests must still pass. In particular do not give the
kernel a recurrence to unfold again for every digit. Check
Mathlib.Tactic.Eval import cost and measure the full replay.

## Trade

W19.13 in ReaderTradeCensus2752. Reserve 3716 B of the 21716 B
for the fold, imports, definitions, and overlap with source
shortening. Model 5 extra CPU seconds for one additional import
and eight generation calls, with no credit on the decisions.
The table alternative spends 18000 B to remove that generation
work. This is an estimate pending a timed queue pilot.
