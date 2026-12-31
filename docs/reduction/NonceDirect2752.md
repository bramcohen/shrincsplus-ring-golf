# Installing the direct prescriptions

For 5.1.2.6 and 5.7 use DirectGate of
[Uniform2752NonceDirectGate](../../src/Uniform2752NonceDirectGate.lean)
at 16bdc0301. This gives the menu change, its exact effect on the
free cells, and the additional local sampling condition. It does
not assume that a previously proved marginal survives refinement.

## Install on the input row

~~~lean
def pin {V : Type} (d : Menu V) : Menu V :=
  {d with recorded := fun q => d.recorded q ∨ Direct q
          fixed := fun q => d.fixed q ∨ Direct q}

def directRow {V : Type} (r : SignedRow V) : SignedRow V :=
  {r with input := pin r.input}

theorem pin_fixed {V : Type} (d : Menu V) : Fixed (pin d) :=
  fun _ h => ⟨Or.inr h, Or.inr h⟩
~~~

Take rows' t = directRow (rows t) **before** forming returnSource,
and use these same rows' in returnInput and returnRows. The slot
for E in the support selector is determined by raw, seed and
ordinaryHash, all unchanged here. Thus it makes no reference to
the final return table. To obtain Fixed on either compiled menu,
trace just the two inclusions from pin_fixed.

* returnInput changes signing only. scanInput inserts keptScan
  by disjunction on fixed and leaves recorded. poolInput uses
  that row. grantInput changes hide. examinedInput changes examined.
* vectorSource adds extraRecorded by disjunction on recorded and
  keeps fixed. MenuSource.build supplies the packet field and
  installs the cache without changing either predicate. The
  supplier variant using the eligible selector has the identical
  two projections.
* compiled adds rootCells by disjunction on fixed. SignedRow.menu
  and Signing.menu do not change either field. Thus use Or.inl
  through every extension on the corresponding predicate.

Apply DirectGate.read now at an actual Attached and Keeps with the
bank bound. In particular no extra upper membership assumption is
needed. This establishes the direct part of the eligibility test
in ReaderPhysicalEligible2752 at 3756a6acb. The argument uses the
same initial row for the installation and the Fits relation.

## Exact effect on the free set

For a fixed menu d, seed field S and ordinary H put

    A d = Nfree (N0 (d.layer S H) (N1 (d.four S H))) sk.

Then for every q,

    q ∈ A (pin d) ↔ q ∈ A d ∧ ¬ Direct q.

This also holds with both menus extended by identical additional
recorded and fixed disjuncts. Equivalently, move pin to the end by
associativity and commutativity of disjunction under propext.
Here all the other fields, including keep and the examined sets,
must be fixed in the comparison. Take the two menus on the same
record with the same payload for this local argument. Free set
membership itself ignores the payload.

Indeed, Q and M do not change. The recorded cell set is defined
by recordedCell Q M independently of recorded, and upper membership
uses only keep. Thus all four decoding functions are unchanged.
To avoid comparing dependent choices made by gateAt, expand
FreeGate as existence of a family index and decoded cell with
false prescription. The forward implication uses gateAt_some.
For the reverse use existence in the definition of gateAt, then
FamDisj from Menu.disjoint forces the chosen index to be the
given one and injectivity of some identifies its cell. Split the
index into 0,1,2,3. On 0,1 the prescriptions do not change. At
2 the new prescription is the old one or Direct q. At 3 the same
is true because Direct implies cls q = none, so UData.Presc uses
fixedP there. For both cases reduce the decoded subtype's value
to q by dec_enc. This proves the off-Direct equivalence for N1
by mem_N1.

At a Direct query the low byte is 0 or 4, excluding the quarter
and middle decoders exactly as in gate_none_low. Every possible
decoded cell at 2 or 3 is now prescribed. Thus the new N1 omits
this query. It is also absent from Ndeep by shape_disj. Elsewhere
Ndeep is identical since the kind and gen data of Menu.layer are
unchanged. Expand N0 as union and filter both sides by the same
nongenuine predicate to conclude. Bank.included puts every removed
query in D. There is no adjustment outside D.

In the service, a Direct read at family 2 or 3 now returns some
(H q) for every history, by recorded.ans and UData.ans. If there
is no family, gateOther already returns some (H q). No timed
upper release is needed for the nonchain branch. This changes
the service on previously free inputs. Its law must be taken at
the new prescriptions.

## Counting at the refined mask

Apply [NonceCylinder2752](NonceCylinder2752.md) to the physical
column after genuine overwrites. Assume its eligible mass at fixed
coin and old mask A is stable under changing any word in A.
Let C = {q | Direct q}. The new mass at B is the sum over A
with A minus C equal to B. For q in B every such summand is
stable under changing q, since q lies in every such A. Hence
the sum is stable. Apply resample_one_mask and add back the
ineligible mass. The retained words on C are the ordinary
physical answers, by the gate calculation and by disjointness
from genuine forms. This proves the refinement step with neither
a multiplicative loss nor a new denominator. It requires the
initial mask stability for the final selector, eligibility and
other records before this last subtraction.

The weaker assertion that the old refilled marginal alone suffices
is false. Take two fair bits, every row eligible, and one coin value.
On even parity let A consist of the first coordinate. On odd parity
let it consist of the second. For any output exactly one even and
one odd input can produce it, each contributing 1/8, so the original
refill is uniform. Remove coordinate one from every free set. Now
each even input stays put. Each even output has probability
1/4 + 1/8 = 3/8 and each odd output has probability 1/8.
This violates the uniform upper bound. The example explains why
Room by itself cannot replace the fixed-mask hypothesis.
