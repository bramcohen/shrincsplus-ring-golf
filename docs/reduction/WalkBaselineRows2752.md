# Walk baseline allocation and rejected combined option

The 69 rows of [LowBillCensus](LowBillCensus2752.md) under
6.1.3.2 are simultaneous proof obligations. Use the G4.2
family split of ResourceLedger2752 at 66f860d7e. The 54
guard and 128 source files are common to those rows in the
ledger scenario. Distribute 523775 source bytes equally,
giving the first 65 rows an extra byte to keep the sum
exact. This is an allocation, not an estimate of which
files depend on each load. Use the 7 GiB shard assumption
of [LowBillTrades](LowBillTrades2752.md) for all widths.
Peaks are maxima and are not additive. The three samples
in G4.2 include a peak of 7.306 GiB, so even the shared
baseline assumption could be low.

For each q and width sum over x=0..q, c=6..q−x the count

    (1+3[x>0]) (1+4(q−x−c)) ∑_{n=6}^c (n+1).

As in SourceRankEnvelope2752 at 16e20263b, the first factor
counts tagged hot states, the second counts all possible
residuals and tags and the last counts broad splits before
the proposed rank envelope. Charge six channels and six steps
at 30 μs twice. Each width has the same dense geometry.
This distributes exactly the existing **broad rank** proxy,
not all work needed for a Walk check. Across widths the
sum is 64452.348 seconds, rounded up to 64453 at the parent.
For example q=6 takes 0.01512 seconds per width on this loop
alone, while q=28 takes 4476.56544. The positive small-load
setup time is outside these figures. These estimates are
sufficient to reject dense enumeration even before counting
verification of the remaining loops.

    python3 -I -B docs/reduction/scripts/WalkBaselineRows2752.py

SHA-256 of stdout including LF is
`c6c9e3b18a86e02496992e6261da197c2b7de7d7b4f7384e28547faf70dd7a81`.
After the inventory the fields are q, width, allocated bytes,
microseconds, peak GiB.

## Trade decision

**Rejected** at 6.1.3.1 as a replacement for both existing
Walk trades. [WalkCombinedCost](WalkCombinedCost2752.md)
puts the loops at **21301 seconds** against 1100, and
the whole scenario at 22296 seconds. The earlier 544-second
figure covered rank applications only. The extra 190000
source bytes and provisional +33 μG price were for this
alternative alone. No credit or budget is reserved for it.
The security price was never certified for all loads.
Keep 6.1.3 and 6.1.3.2 separate. The time and byte columns
of the baseline continue to refer to the original approach.
