# Middle-date book installation and the load-29 transport dispatch

The references to Heavy modules below use aa5d12e5a. This note separates the finite indexing and price substitutions from the remaining numerical requirements in 3.3.2. It gives conditional implications only.

## Transport at the split

Use [Uniform2752RetainedTransportCheck](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1b6c24256/src/Uniform2752RetainedTransportCheck.lean) and its nine TransportRows modules. Given the exact Tables.transport premises at 2c1b0c3c0, normalize the endpoint set to {1,2,3,4,5,8,13,20,33}. For each member e use triples1 through triples33 at that literal endpoint to obtain triplesOk e (List.range 36) = true. Apply spec_of_triples with List.mem_range.mpr hj and hb. This yields exactly TransportSpec e j b. There is no additional numerical comparison and no extension to unsupported flags. The distinct donor revisions must still be assembled and validated.

## Physical indices

Use [the common picks](HeavyCommonPicks2752.md) and [ordinary pins](HeavyOrdinaryPins2752.md). Write C for the image of the first key on the nonempty trial fibre. Use the given physical target p. For a large or small pick let i be its age and z its coordinate. The large arc bound and Small.inside respectively give 0 ≤ z ≤ 2^i. Write s for the target site at j and d for its direction. Assign role first j i with point congruent modulo 2049 to

    2^(i+1) s + 1024 + (if d then z else 2^(i+1)−z).

This satisfies placed at lag i+1. For d true the sibling is 2s and firstFrame is unreflected. For d false the sibling is 2s+1 and reflection sends the point to −1025+z, congruent to 1024+z. Thus both branches give Fits.frames. The role gives Fits.roles and the first clause of Ledger.Physical. Shared large picks have identical pins since neither parameter uses the small list. The two tag tests, arc projection, list enumeration and small membership complete Fits when the list conditions hold.

Use a distinct index for each guard ordinal, even when shifts repeat. Assign guard role and point p.site 44 plus its shift reduced modulo 2049. Each of 512,1537,513,1536,1024,1025 lies in [512,1537], giving distant, align and zero deduction.

For extra ordinal i in block z set t to turn l f y z applied to the inverse of numbering k l f v y z at i. This is 4z+a for a in Fin 4, so t < 44. Assign role arrival t and point otherPar (p.site t) (p.dir t). Set D to the entering count plus i. These formulas give both the Representative arrival clause and the Rates.arrived clause by substitution of plan.incoming. The sink bijection sends each summand to its tagged copy. In particular it keeps distinct arrivals at the same turn. HeavySlotSort.turn_le supplies date order. No choice of inverse numbering from a different history is needed.

For direct sites Realizes follows by unfolding siteD. For outer sites subtract p.site(t+1) from siteO modulo 2049. The result is 1024−1 for a true direction and 1024+2 for false. Marker Realizes follows from the ordinary pin formula, and arrival Realizes is the definition of otherPar. These exhaust the remaining roles in Ledger.Physical.

## Checks on support and size

The live inequality on a site of date t is equivalent to 4+k+t ≥ 11. The direct and outer insertions use exactly these tests. First, marker and guard dates in the middle band satisfy the inequality outright. For each extra arrival one must recover membership of its turn in support from the actual row. HeavyMeetingForce.supported does so once the physical arrival witness is supplied. For D ≤ q use an injective list of first labels or a list length bound of q+1. For extra arrivals use disjoint entering and arriving label sets of total cardinality at most q, counting a compulsory arrival only once. These are genuine support requirements on the chosen rows.

There are at most 44×2 singleton sites. Each polynomial date has at most 255+8=263 keys before the two removals. There are at most nine such dates. At height h a forest uses at most 2^h−1+h distinct marks by the coordinate bounds, for a total at most 538 over heights one through eight. There are at most 4 guards and 11×14 additional arrivals. Thus the non-first part uses at most 88+2367+538+158 = 3151 indices. The first part has exactly the sum of large lengths over distinct large lists plus the sum of small lengths over C. If each pair has length at most q+1, the first part uses at most 46 times the cardinality of C.

## Rate and head interface

Use the line at the actual mask. At a pre-36 ordinary site with root t set the donor to vector (A.v t) K.alpha evaluated at slot of its port. This is a natural lookup divided by a natural, hence nonnegative. It attains the Selections port bound. At later ordinary roots take the nonnegative donor required by the late purchase, and set unused and sink entries to zero. Any chosen first donor must also be nonnegative. This supplies donor0 conditional on those remaining choices. The certificate still needs the actual vector lengths, early zero entries and simultaneous purchase bounds.

Set d to Destination.fee at I.triple. HeavyHeadPhysical.fee_nn and fee_eq give hd and the fee comparison at I.j=j. Put p₀(x) equal to Ledger.quote on the site role. Then Ledger.upper is definitionally clipped p₀ D. For Quoted it suffices to check p₀ at first roles j i for the nine possible ages, since quote factors through the role. On the triple branch use T equal to the image of first lists in C. Check T is contained in triples, companions are empty and T.card times Model.falling R 2048 3 is at most the first height. Apply HeavyHeadPickCharge.triple_heads. On the other branch use Uniform.length and Uniform.zero with fixed_eq from the common construction. HeavyHeadPickBundle.bundle gives the mixed family. With Grid on its assembly, mixed_heads gives the same jointHeads conclusion for the other flag. Both implications use Lot, physical placement, the common physicalEdge and the same Quoted bound. This leaves the scalar inequalities, Grid and purchase inputs outstanding.
