# One simultaneous acquisition in the sweep

[RetainedContact §§5–6](RetainedContact2752.md) uses an acquisition
inequality (4) at ordinary roots and a joint head inequality (5)
at the first root. Donor.records_price has (4) as a premise for
all roots. To keep (5) intact, split the root list as pre ++ [v] ++ post.
Represent a first marker by its site together with its ordinal in the
chronologically sorted selected set. Only valid numbered sets have
nonzero coefficient. This makes the first deduction a fixed function
of the token. No extra multiplicity is introduced since each selected
set has a unique numbering with deterministic ties. Never sum a donor
increment over all possible ordinals. The first increment comes from
(5) once, on valid sets. For an A sink similarly use its chronological
ordinal among additional arrivals of the block.

Work in probability units, with b the basic prices after deductions.
Pay pre by matching_aux, leaving c = finalBase pre b. At v partition
matchings on R by S = residual R f, the destinations still unmatched.
For each subset S of R use the premise

    Σ_{f : residual R f = S} acquire(v.coeff,P,tails f) edges(v.edge,R,f)
       ≤ v.H ∏_{y∈R∖S} increment(y).

Here f ranges over matchings, so on R∖S it is exactly an injection
of the named heads to tails. Expand acquire to see (5) with P the
full site prices after deductions. Within each summand the acquired
sites can still be supplied by earlier roots. Use insert_bound and
edge_product to factor out the *current* product of c on S. Only
acquired sites may be enlarged to P using c≤P. Summing over S by
prod_add gives v.H times the product of c+increment over R.
This proof also covers S=R and R empty.

Use matching_aux again on post with starting vector c+increment.
Ordinary roots may be certified at a common P bounding the final
vector, by certify_at. To pass back to a chronological contact process
use RecordProcess.bound, integrate_le_sum and flat_le exactly as in
records_price, stopping at matchingSum. Scalar factors for fixed run
bits may be held outside this entire calculation.
