# R.12 — use the observed lookup for the desk

Paper audit of NoncePaidBase2752 at 95064b862c and
NoncePosteriorStart2752 at 86ab5257c6. Implementation references and
numerical widths measured by reading the source at 1fbd8afc18.

## Both constructions work with their stated qualifications

Use paidBase hb input. Its owner projection expands to the body of
focusedCalls, so applying paidFocusedCalls again changes no field.
Conversely applying it to any C reads only C.ht3. Hence the fixed
point is unique **given** ht3 = topCyl hb. Without that constraint
the fixed point equation leaves ht3 untouched. This resolves the
base construction in ReaderStartRepair2752. Use the constant
raw/secret wrappers of NoncePaidBaseChecklist2752 when lifting the
four row functions to W2752 and tagInputs2752. The population and
billing signatures must share this input before sel.

For posteriorData take freshAtMember, H = obsHead_fresh, A the
decoded salt and G the service-free selected game in ReaderStartRepair2752.
By liftedPerm2752_row the head is the transported observation.
At every message writeNat yields

    (A.toNat div 2^92) * 2^92 + A.toNat mod 2^92 = A.toNat.

Here A abbreviates that message's word. The identity uses H's
actual start formula. Therefore the entire word survives, so the
same auxiliary marginal used in the column swaps is available.
The cache and quarter fixed point follows since neither signing
field enters ordinaryVector or orderedTable. The opening lemma
with its digest premise is valid. No digest equality follows from
the two start lemmas.

## A weaker exact test for the suffix response

For each reference copy use the actual installed signing reply y,
including none, but compute

    o = opening (config G) H.1 H.2
    E = es.map (annotate o)

with the **posterior** head and the ordinary issued history es.
Change the sign constraint in ReaderTagLeafProjection2752 to

    P(b,E,m,o m) = { y from all occurrences with this key }.

Use this same E in the read constraints W and action keys. Do not
substitute the installed opening into any key. This works because
Lookup and the optional signature are separate components of
Internal in Uniform2752ReaderTicket. Sheet.resolvedFor calls
payload E m (o m) even for a none lookup. The actual reply is a
value required of the payload, not the rule for computing its key.

Necessity for reproducing these replies follows by evaluating the
same function twice. For sufficiency take the unique value on
nonempty P, default none. At a sign, Sheet.specializedFor and
unpack_record identify exactly E and o m, hence the chosen y.
Appending the ordinary event and mapping annotate o gives the next
annotated history by the definition of annotate. At a framed read
the positive posterior indicator gives fib(l,H.2 l) equal to the
actual word. At an ordinary fresh read a single some word works
iff all desired words agree, and none works iff every desired
word is its own fallback. This proves the W test by cases on the
one common option. Repeats and padding still require the original
cache and padding tests. Induction therefore compares the ordinary
response paths without equality of the two openings. This removes
a sufficient premise of the previous reduction. It does not prove
P consistency. In particular a none posterior lookup can pool
different actual replies, which would be a genuine obstruction.

## Fee and hit with no pointwise overcharge requirement

For each free action key collect the occurrences on the above
paths. Existentially choose a balance sequence on each copy and
one mark position for each required hit lacking a terminal signal.
For a copy also choose rational allowances r_i whose **sum** is
at least the required rowFee when usable. At each occurrence retain
actions whose guarded or budget-rejected choice realizes the given
next balance, charges at least r_i, and marks the actual answer if
designated. Apply the same tests directly to forced steps, including
blank 11 at an absent snapshot. Intersect per key across all copies.
Signal must be evaluated on the actual terminalCore of the posterior
player, not inferred from a signing lookup. Once payloads and words
are fixed this core is independent of bids by Desk.same_panel.

Nonempty intersections suffice by choice and induction on the
balance transition, then summation in ServiceTag.rateSum and the
disjunction defining marked. Conversely, for any successful common
action assignment on these paths take the actual balances, actual
tick fees as r_i and a witnessing suffixHit position when signal
fails. This proves necessity as well for this action family. In
particular failure of the stronger per-step domination test alone
cannot refute the total fee obligation. Empty suffixes give an
empty sum and require signal for any required mark.

## Sampling boundary

For a fixed raw release policy apply NoncePolicyDraw.policyDraw to
the pinned d, using ordered Room, the common inside and message
coverage, representation and nonempty auxiliary type. It returns
one back and readout with Physical, DirectAgreement, UpperRows and
AtDraw on the policy winner rows. Thus a separate arbitrary-back
transport is unnecessary in that setting. The outstanding sampling
input is Room on these ordered rows, in particular the fresh column
stability in #569 and the matching mask/fixed identities. If release
depends on more than raw, policyDraw alone does not suffice.

Still open are the concrete P and W tests, padding, alignment of
tree and tape, and simultaneous balance, fee and mark feasibility.
The response reduction bypasses digest equality only for the desk
comparison. It does not establish a separate theorem identifying
Wins with the posterior decoder or any release proof requiring that
identity.
