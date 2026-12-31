# Paid cylinder audit

Reviewed ReaderPaidCylinder2752 at 3d27100b0 against R3uCalls2752
and dependencies at a4561e219. The argument supplies the three lower
Paid components on paper, conditional on the tagged physical inputs for
actual coverage. It leaves the production of TaggedLeaf, HT3 and owner
coverage separate. I found no need for an equality of pre-builder
states or a common launch hash.

## A return cannot occur twice

For any prefix of length n from a to a successful return z under g,
let j be the cost of its deterministic path from z to successPC.
Retain the following strengthening of the continuation proof, using
the opens of SignLogPathCut2752 and Issue.

```lean
∀ d : ℕ, 0 < d → d ≤ j →
  ∃ b, Prefix image g (stop l) z b d ∧ b.pc ≠ resultPC l
```

Here j is the length obtained in the construction of cut_framed.
For the part **after** the three dispatch steps prove the stronger
version allowing d = 0. In the empty Steps case use Prefix.refl
and successPC ≠ resultPC. In the step case exclude the reveal
alternative of Inside by remain and avoid exactly as in before_reveal.
At zero use membership of the current PC in windows. The three
forbidden addresses 0x1c88, 0x1e10, 0x1f74 are outside all four
windows. At d = e+1 append the induction prefix of length e to the
ordinary step, using move to supply Inside. For the original path
take d = 1 or 2 from the first two steps of selected_both, with PCs
callPC+8 and callPC+16. For d ≥ 3 prepend its complete prefix to
the strengthened result at d−3. This handles the junction even if
the part following dispatch has length zero.

If another return prefix has length m > n, evaluate the completed
first path by Prefix.finish at fuel (n+j)+m. The second prefix at
slack n+j gives

    n+j = m + (observe image g (stop l) (n+j) z').2.

Thus 0 < m−n ≤ j. Append the witness at m−n to the first return.
Its endpoint and z' agree by evaluating both prefixes at slack zero.
This contradicts the PC inequality. For two successes reverse their
roles to exclude m < n. A miss is excluded separately by finishing
extend_zero and the successful path at the sum of their lengths.
The two stop PCs differ in every layer. With equal lengths use the
zero-slack trace equalities to get the ordered lists, repeats included.

## Common outputs and misses

Issue.replay needs agreement on the first list only. For two hits
obtain agreement on the intersection from compatibility at each
covered cell. glue_left and glue_right give both replays. For a
matching failed visit take its own hash and use fullBlock on each
covered cell of the hit. CallSide.atSeek transports the physical
side conditions. Together returns one tag and ordered list for
the two starts under the chosen hash. Its peer field uses AtSeek,
Caller and Side, without a second permission premise. The preceding
argument identifies the endpoints of successful replays and forces
the comparison tag to be some G. It never asserts equality of heaps
from equality of machine states.

For every row, Won.shared on a single endpoint gives the required
Picked witness. Descent.same with equal root pair and reflexive
memory makes the label independent of the choice. Across endpoints
use Won.shared for the common G and construct Descent with SameCells
on the chosen path. Descent.label gives equality of the entire Opp
before the newCT reduction. The same proof would not follow from
equality of the single carried residue.

## Coverage obligations for transcription

The unstrengthened heapAllowed supplies only a conditional row
identity. Preserve q.1 = 0 and the actual some-address equation
in treePacket and the callback proof, then through each append of
the seek and recursive search. The tip, optional second tip,
matched pair and root callback exhaust the nonempty cases.
Bank.included uses the first equality and the Cell subtype uses
the second. The builder trace is excluded. SeekEntry.caller gives
a conjunction. Use its first component to run together and its
second to combine setup and roundRoom with request_room. Builder.path
charges 4+i, with i bounded by leafSteps. The four miss steps fit
even at depth zero. TreePath.result applies to the complete prefix
from the physical u, including entry.pre.

For the proposed declarations also open Builder from
SignerLog.Scan.TargetStages.Retry.A5 and Bank from Alias29.U2754.Images.
R3uVisits alone does not open these names. Specialize the address and
carry types at each concrete layer before constructing the three
records. No claim of compilation or new kernel result is made.
