# FirstRow interface at 7ffe19d081

The new target is FirstCover.Quoted in Uniform2752LargeFirstRow at
7ffe19d081. In that version value is an average of a route charge.
It is not the probability of deepAt. In particular prefixOK omits
the negative Immediate test at j. Replacing the route charge by the
deepAt indicator in an upper estimate of value would be unjustified.

Parameterize by the gate G = prefixOK k j and the weight
w = selected (firstPlan q (R e j b)) k j b. The fourth-endpoint
boolean at this interface uses k.val=1, equivalent to k=1 on Fin 3.
For each timeline f take the average of w subject to G, allowed and
physicalPath=f. If no draw satisfies these predicates this average
is zero. Otherwise use the desired branchwise per-history estimate
against scalarPrice for one realizing draw. By physical_cost the
price does not depend on this choice. Apply physical_reflects and
peak_eq to the unique label sequence of each allowed draw. Summing
the gated averages over the chosen sequences gives exactly value
with the endpoint restriction, by distributing the two finite
averages. This identity holds for arbitrary signed weights.

Thus the new one-branch comparison gives value ≤ exactBill.
For the Quoted interface pair this with a supplied FirstRow whose
cost is the corresponding exact bracket and whose directedCost is
bounded by the cap. These are separate row-construction obligations.
There is no need to copy the FirstCover plan or prefix definitions
onto the main-based working branch.
