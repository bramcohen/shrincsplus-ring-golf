# Checking the direct and Walk comparisons

I reviewed the 27 and 68 stage-three rows in 6.1.2 and 6.1.3
respectively at 3ceea05f9 against the Source declarations at
275c88ebb. They pass as conditional paper comparisons using the
reported numerical replays and the source identifications in
SourceReview2752. I did not rerun the full grouped or C++ Walk
evaluations. Below are the checks I made independently and the
hypotheses that must be retained.

## Direct

The nine Nat equalities from zeroNat to directNat in
DirectGroupedTransfer2752 go in the required direction.
SourceNatural.direct_eq identifies the fraction with sourceRow.
A bound on commonPairRow alone would be insufficient since
sourceRow_le goes the other way for this purpose.

After lighting ℓ positions and activating n₁ more, a choice of e
from F=q−ℓ−n₁ free positions cancels e powers of u−1. Thus the
integer remaining is u^(n₁+e)(u−1)^(F−e), even at e=F. Pool at
fixed e and marked state before applying the shared second book.
The common denominator has 500+232+232 binary places besides the
weight and owner denominators. Removing 32 leaves 932. Later
ordinary convolutions at d+rX require the multiplier d^(q−F).
All these upper replacements use nonnegative lanes after inversion.
The four rates must be those in commonPrefix.

For the overlap sum put p'=D+E−s−r. The lower digit H−r+U is
nonnegative. Thus p'≤p by the antidiagonal equation, and the
digit is ≤p'+s≤q. This proves equality without carry. Since
E≥s+r, λ=D−r lies in [0,p] and r≤p−λ. Substituting the degrees
into the exponent gives 51p+42r+48s−64−8y. Multiplication by
2^(42(p−r)) in the numerator therefore permits the common
denominator exponent 93p+48s−64−8y. Handle negative exponents
by multiplication. Keep the empty rear outside zMax, which
explicitly excludes the empty mask. In the fine region retain
the distinct xClass and zClass pooling tests.

In contracted, a pulse at C≥6 forces the three powers and y
to vanish. The factor 8^C cancels the C dependence of the
remaining constant term. This permits pooling the native peaks
before a common ceiling. I ran GroupedPairCheck2752 (the
Uniform2754WorkerThree script with --last) and got 134160
outputs and 1372800 comparisons. The same t=0 attains each
peak of the installed table, justifying the exchange of peak
and sum here. In general the two rows (1,0),(0,1) show why
that exchange would fail.

For integer N the check 10^6 N ≤ pairTicks[q−1]·2^512 is
equivalent to N ≤ directLimit. Multiply by directDen_pos
after applying the transfer. DirectGroupedReplay2752 supplies
all 26 comparisons, including 27 and 28 beyond the prefix.
The optional open ranks do not enter this argument.

## Walk

Use FixedUnit.content_score in SourceContentProof to replace
singleWalk by FixedUnit.total. By unit_eq, factor at b is
exactly the ratio of the first population denominator to that
at b. FixedUnit.mass at 1 is zero. Pairing the forward mass
at b+1 with any continuation gives the preceding mass applied
to ordinaryStep plus factor b times ingress at b. This is
the recurrence at b=1 through 6 by finite distributivity.
The separate term of total is factor 7 times the direct
numerator at zero. Therefore the Z of WalkBill §3 has the
right unit and indices. This uses the six Stored hypotheses,
the zero-root and source identifications, the refined admission
coefficients and the unscaled digit bounds before merging.
The bit arguments for the direct and ordinary terminal differ.

For a positive mantissa alignment by d≥64 the rounded value
is one. Otherwise shift and add one iff discarded bits are
nonzero. Addition thus rounds up and requires at most 65 bits
before normalization. The exact 64 by 64 product fits 128 bits
and shifts by 63 or 64, including renormalization on rounding
to 2^64. The resulting bounds propagate through the positive
recurrence. Signed differences must precede this step.

I checked all 69 proposed upper numerators, including the three
load-six controls, against the exact natural quotient in firstLimit.
The [check](scripts/AuditWalkLimits2752.py) reads the installed
width ticks and pool, reconstructs the six factors of rollUnit
and compares the rational weights to widthAtom times pool over
widthDen. In every case m·2^e fits, and reducing the tick by one
would fail for that proposed upper numerator. The sum is
113464697411. The smallest relative integer slack is about
7.53·10^−13 at q=22, width 32. This is a conversion check.
The bound Z≤m·2^e still relies on the evaluator replay.

Finally, A+B+C+1 exceeds the sum of three passing numerators.
The three weights r²+1, r²+r, r² encode the first two and their
total with the third. Thus checkWidths_iff via check_iff gives
the packed comparison without separate per-stage ceilings.
Use the union equalities through final_eq and final_sound on
all active widths together with the direct conjunct. No pooling
credit or change to either price follows from this audit.

The SHA256 of AuditWalkLimits2752.py stdout including final LF is
929427c63ba39954f466d5b2f93819c890983746ec296de344109db2cc408a62.
