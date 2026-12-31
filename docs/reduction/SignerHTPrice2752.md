# The three screened HT prices on the first list

This discharges the numerical and ideal search part of the fresh
success comparisons in §7.8.5.5. The transfer to the machine uses the
physical query assignment, ordered prefix and charge comparisons.
All Lean file names below refer to main at 9b5586cc3 unless indicated.
The inputs are the strict screened counts. Substituting the acceptance
hypothesis of Alias29Concrete.search_fee would require a separate
change of parameters.

## The old prefix being priced

Use the old limits at every site. The larger HT0 row will be compared
up to this prefix. Define x = floor(2²⁴/131) times the screened count
for layer i+1 divided by 2¹⁴⁴. This is the probability of an issue on
a new word for a fixed legal carry. Put R = 2^(16/3744996), S = 2⁶⁴,
and y = 1 − (1−x)R. In the following table C is the child cap, O the
root offer count and d the root modulus.

| Tree | d | C | O | Left | Right | Tip weight | Setup | Fee | Total |
|---|---:|---:|---:|---|---|---:|---:|---:|---:|
| HT0 | 124 | 10611 | 898520 | c8 | c8 | 1 | 570411 | 46327 | 616738 |
| HT1 | 78 | 9270 | 1090041 | c9 | c16 | 2 | 917683 | 52775 | 970458 |
| HT2 | 90 | 10988 | 1328199 | c8 | c8 | 2 | 570411 | 47325 | 617736 |

Use shape_eq, childL and childR in Uniform2752LowTables0P3,
Uniform2752LowTables1P6 and Uniform2752LowTables2P3. In particular
the two HT1 children have different price tables. The two
calls of a double tip are accounted for by one call when the
parent consumes the tip and one at the leaf. Decode and handoff are
ordinary instructions. Setup here uses LowerLeafBridge.All.prices
and SignLogCapBuilder2752.accounting at df3dfa691. A previously
paid upper search stays in the incoming weight, so the current stage
does not prepay an extra sibling computation for a future search.

## Demand and cost

Prepare independent labels for all nonroot output ordinals. At each
join take the two lists of residues modulo its own modulus. Start
with exact uniform residues. These groups are disjoint since each
child has one parent. Also prepare independent offers. The previous
physical replies, including the leaf data and the incoming carry,
are fixed before this experiment. The labels for unmade requests
remain available as unused independent coordinates.

For a demand t at a join with child cap c, let s be the first number
of alternating child reads whose rectangle contains t matches, or
2c if it never does. Use zero for t = 0. A search that stops midway
through the last partner scan has still read exactly s children.
Its child demands are ceil(s/2) and floor(s/2). Charge one block
for each of those s child entries and recurse on these two demands.
At a leaf charge only (wt−1)t. This defines an ideal cost even on
padded arrays with shortages. If the next requested entry cannot
actually be supplied we make no physical comparison on that tape.

For each fixed t within a child's output cap the expected exponential
of its ideal cost is bounded by its table entry divided by S. Prove
this by induction on Uniform2752SaltQuote.Levels. The leaf inequality
is the tip field. At a join expose only the two residue lists read
by that join. They determine s. The two child computations use
disjoint unexposed groups since their own outputs are charged at
the parent. Apply their bounds at the two fixed demands, multiply
and include R^s. The mean over s is Salt.step, bounded by the join
field. ChildRepair.Table supplies Levels and table monotonicity.
No conditioning on whether any list is short enters this argument.

## From geometric offers to the root certificate

Write A and D for the two child tables normalized by S and put

    G(s) = R^s A(ceil(s/2)) D(floor(s/2)).

Take t to be the first successful offer truncated at O, charging O
also on exhaustion. These independent trials ignore the refusal
stop. On an ordinary successful prefix there was no earlier refusal
stop, and the physical offer count equals t. Let F(t) be the mean
of G(s) over the root lists at fixed demand t. The ideal exponential
moment including one block per offer is at most

    geo x O (fun t => R^t F(t)) ≤ x R / y · geo y O F.

Here use Alias29PortGeo.geo_tilt and nonnegativity. For the Bill J
of the corresponding Uniform2752LowTables{0,1,2}Root, J.B/2¹⁴⁴ = x.
Alias29SearchRates.zS_rate supplies za ≤ R S ≤ zn. Apply Bill.good
to the Boolean first component of root, giving 0 < y ≤ 1.

For fixed s < 2C the event of reading another child is exactly
that the current rectangle contains fewer than t matches. Let P(s)
be the mean of (1−y) raised to the number of matches in independent
lists of lengths ceil(s/2), floor(s/2) with d labels, extended to
all s by the same definition. On averaging the event over the tilted
truncated demand the probability is at most P(s), by geo_pT.
In particular if the count reaches O the event has probability zero.
P(0) = 1. Coupling the lists by extension proves antitonicity
as in Alias29PortJoint.sv_anti. At positive right length,
Alias29PortGeo.sv_le with the finite type Fin d is exactly the svF
inequality required by Uniform2754ChainServiceNewJoint.checkBill_ok.

Since G is nondecreasing through 2C, telescoping G over the individual
reads and applying these survival bounds gives

    geo y O F ≤ G(0) + Σ_{s<2C} P(s) (G(s+1) − G(s)).

The table lengths and monotonicity come from root and the two child
certificates. The right side times x R / y is at most J.R/S by
checkBill_ok. This argument applies directly for moduli 124, 78
and 90 and uses no rounding to a power of two.

## Residues and exceptional tapes

Apply the residue comparison to the whole nonnegative ideal cost
function, before excluding any defects. Each uniform word has at
least 119 retained low bits, and every modulus m is at most 512.
Compared with a uniform residue, a single fibre has density at
most 1 + m/2¹¹⁹ ≤ 1 + 2⁻¹¹⁰. A double tip whose output retains
119 bits has parent modulus one. Uniform2752LowClashCounts gives
at most 1023 groups with at most 21976 entries each, including
both lists. Independence gives the product of these density
bounds. Call that product bound b.

The last section of scripts/SignerPriceCheck2752.py reads the six
table files and links J.B, the shapes, two tip weights, root table
names and fee declarations to the strict sheet and screen census.
It independently checks with outward rounding

    b J.R/S ≤ (J.R + 2⁴⁰ + 1)/S ≤ Sr_{i+1} R^fee.

The second comparison uses the lower endpoint za/S, with
(za/S)^3744996 < 65536. The script does not recheck the Lean
child or root certificates. The proof above uses their statements.

For actual success on the old good prefix use the ideal cost plus
the setup in the table. Drop the restriction to that event only
after bounding its integrand by the nonnegative ideal charge.
Every other success costs at most the hard factor times its indicator.
Consequently the ordinary term is at most Sr_{i+1} R^total and the
exception term at most D_{i+1} B_{i+1} under the assignment and
defect bounds in SignerPriceCheck2752.md. The rate used in all the
table proofs was R. Only now may one enlarge the final powers to
the rational upper rate used by that script.
