# Reader row count with a fixed decoded seed

astra-w21, R.13.2.2. This note uses the existing posterior kernel, fixed
installed execution, and the seed-refined tag proposed in ReaderRoomRoute2752.

Write $S$ for the existing finite type of decoded seed words. Fix a raw
table $u$, a seed $s$ in $S$, a dummy secret $k$, a live spliced table $t$,
a posterior fiber $f$, and reader coins $c$. The refined tag has these
coordinates. Its law is the product of the previous tag law with the
uniform draw on $S$. In the row map use the decoded coordinate $x.1$ for
that draw. The observation still consists of the same start table $r$
and digest table $o$.

For fixed salt table $\sigma$, write $h$ for the ordinary table and $d$
for the dummy message words. The summand is the posterior kernel at
$(u,h,(s,\sigma,k,d,\mathrm{some}\,f))$, restricted by

$$
  \mathrm{spliceMsg}(\phi_s(h),d)=t,\qquad
  \operatorname{dec}_t(\mathrm{msgWords}(h))=o.
$$

Reindex $(d,h)$ by $(d,\phi_s(h))$. This is the product of the identity
and the existing fixed-seed permutation. The shift preserves message
words. Splicing on the message coordinates preserves paid decisions and
the decoder, so the condition on $t$ allows the live weight and decoder
for $t$ to be used throughout this summand. For each message-word table
$v$, there is exactly one pair on the splicing fiber with pre-splice
message words $v$. Its dummy words are the message words from $t$, and its
shifted table agrees with $t$ outside the message coordinates and with $v$
there. Summing therefore gives exactly

$$
  \mathrm{auxiliaryWeight}\cdot
  \mathrm{sfWeight}(\operatorname{dec}_t,f)\cdot
  \prod_{q\in\mathrm{Salt}\times\mathrm{Message}}
       |\{w:\operatorname{dec}_t(w)=o(q)\}|.
$$

Here $\mathrm{auxiliaryWeight}=(|S|\,|\mathrm{SaltTable}|\,
|\mathrm{SecretKey}|\,|\mathrm{DummyWords}|)^{-1}$, as in the installed
kernel. In the unrefined count a sum over $s$ cancels $|S|^{-1}$.
The fixed-seed count keeps this factor. The proof evaluates the
fixed-seed summand directly, so it also applies at observation values of
zero mass.

Summing over $\sigma$ with starts $r$ gives
$|\{\sigma:\mathrm{starts}(\sigma)=r\}|/|\mathrm{SaltTable}|=
|\mathrm{Starts}|^{-1}$. The number of dummy words is the product
of the word-alphabet sizes over the message coordinates. Dividing by
$|\mathrm{Tables}\,D|$ then gives the fixed-seed output-event fraction

$$
  |S|^{-1}|\mathrm{SecretKey}|^{-1}|\mathrm{Tables}\,D|^{-1}
  |\mathrm{Starts}|^{-1}\,\mathrm{sfWeight}(\operatorname{dec}_t,f)\,
  \prod_q \frac{|\{w:\operatorname{dec}_t(w)=o(q)\}|}{|\mathrm{Word}|}.
$$

For the exact decoded-ticket count, extend the output-event predicate by
$x.1=s$. Its subtype over $(h,x)$ is equivalent to the sigma type over
the salt-start fiber and $(d,h)$ satisfying the two displayed checks.
The inverse uses the same $(s,k,f)$ and restores the checked salt and
table. Apply the existing decoded-kernel event-count theorem before
reindexing the weighted sum. The raw and reader-coin tickets contribute
their existing factors. These, together with the secret, ordinary-table,
fiber and seed factors, are exactly the refined tag's point mass. The
result is the refined tag point mass times the same start and digest
probabilities. No division by a tag or observation probability enters
the argument.

The Lean interface has three statements. `posterior_one_seed_mass` is
the previous fixed-mass result without the outer seed sum or its
cardinality multiplier. `posterior_fixed_seed_start_fraction` retains
the seed inverse after the salt sum, with the displayed rational
factorization. `posterior_seed_output_event_fraction` expresses this
same right-hand side for the normalized cardinality of decoded slots
satisfying the old event and `x.1 = seed`. The existing unrefined
statements are retained. The refined tag construction supplies the
projection used in the final row-event equivalence.

## Specialization to the installed decoder

The installed assembly already defines $\mathrm{kernel}$ and
$\mathrm{decoded}$ in $\mathrm{InstalledPosterior}$. Use that decoder
and its slot count on the left-hand side of the event theorem. The
fixed-seed mass proof unfolds the installed kernel at one payload. The
shift is exactly the installed $\mathrm{shift}$, and the message
words are exactly $\mathrm{observedWords}$, obtained from
$\mathrm{messages}$. The unshifted target decoder used on the right is

$$
 \operatorname{decoderP}\bigl(\mathrm{point2752},
    \mathrm{quietScan}(\mathrm{carryOfTop}(u,t)),
    \mathrm{decisions}(\mathrm{bank},\mathrm{paidBase},t)\bigr).
$$

For the comparison with the shifted-table decoder, apply
$\mathrm{carry\_splice}$ and the paid-foot preservation lemma for
$\mathrm{decisions}$ on the splicing fiber. This avoids any comparison
of slot orderings between two independently specified decoders. The
defined event tests the first coordinate of the actual decoded payload,
then its secret, fiber, salt starts, spliced shifted table and digest
observation. The event theorem concludes the same displayed fraction
using the cardinality of the actual installed slots. A subsequent
ticket calculation can then use the installed proposal and observation
projections without converting between two kernel slot types.

## Full rows and observations

On the installed full row type, first fix the raw and coin ticket
values, then test the installed slot event above. The full row's
remaining tag-ticket coordinate is unrestricted. Its cardinality
cancels between the two sides of the normalized ticket fraction. This
gives the fixed-seed event fraction multiplied by the raw-table and
reader-coin probabilities. The product of these factors with the
uniform seed, dummy secret, ordinary table and posterior fiber factors
is the refined tag mass. The remaining uniform-start and digest-fiber
factors are the probabilities of the two table observations. All three
point factors are nonnegative, so their rational product casts to the
product of probabilities.

To identify this event with the active installed proposal at a tag,
compare the raw table, coin, secret, spliced table, fiber and seed
coordinates. The forward implication reads these fields from the
proposal and then compares observations using the paid decisions and
carry at the spliced table. Conversely, when the six fields match, the
target's live paid decisions agree with the decisions on the shifted
ordinary table by splice preservation. This proves the installed fresh
flag before constructing the proposal. The proposal succeeds on its
own decoded fiber and coin support. The tag coordinates determine the
tag, and the unchanged message words and salt starts give the required
observation. For the slot form the physical slot input and paid failure
must supply the same decoder used at the target. The configured initial
start distribution is the uniform draw on the existing salt type.

## Concrete selector and proposal

Use the paid base and forward leaves from the installed population.
At a live leaf with key $(u,k,t)$, form the product of the existing
positive coin draw, the positive fiber draw at the target decoder for
$(u,t)$, and the uniform seed draw. Their product with the leaf weight
defines the tag. The six stored coordinates determine the leaf and
selector values, since the only other leaf field is unit and the
positivity and liveness evidence is propositional. The leaf weight is
the raw point mass times the uniform key and ordinary-table masses.
Thus the tag point mass is exactly the one used by the full row count.

Use the actual decoded payload for the row proposal. At a fresh row,
the decoded slot itself witnesses positive multiplicity in the fiber
of its payload, so the kernel mass of that payload is positive.
Consequently the live branch contains a fiber and that fiber has
positive selector weight. Splice preservation gives the same
decoder at the proposed target table. The coin ticket witnesses
positive coin weight, and every seed is in the uniform draw. These
facts construct the unique live tag with the six row coordinates.
Define the row observation by applying the shifted-table decoder
to the ordinary message words and projecting the actual salt starts.
For the slot form, only the independent physical slot input alignment
remains as a hypothesis.

## Physical slot identity

Make the existing SignedRow TagRecord from the refined tag's raw table,
target table, coin sample output and fiber. Its carry is definitionally
carryOfTop on those same raw and target tables. The existing tagLeaf
constructor sets this carry in the leaf and installs the tag's selector
in the given desk. ReaderLeaf.physical turns that carry into quietScan.
For an active tag, Log.slots projects the input of the physical slot as
this same quiet scan. Hence the slot identity in seeded_active_count is
reflexive for every desk family. This construction leaves the desk
family available for the visible-history and release proofs.

For a successful row proposal, the record's raw table and coin output
come from the same row ticket. Its target is the splicing of the
shifted row table. Cleaning that target equals cleaning the ordinary
row table by cleanTab_spliceMsg and cleanTab_phiShift. These three
equalities provide the alignment interface without requiring equality
of spliced shifted and spliced ordinary tables.

## A usable grid copy has a proposal

This is the h_usable_tag input of ReaderInstalledSuffixBill2752
on the seeded winner. For a usable carrier, flatten it using
the winner's template at Q - 6. Its first row coordinate is
eligible, by the definition of expanded usability. Take the
member consisting of exactly this row and that eligibility.
The grid row is the prefix strip of the same row. By
liftedPerm2752_row, its matched image is movedRow of this
member. The latter is fresh and has a proposal by
movedRow_fresh and movedRow_proposal. The installed grid tag
applies the fresh guard and proposal to this same matched row,
so it is some b. In particular a missing grid tag implies
the carrier is unusable. No event or fee estimate is used.
