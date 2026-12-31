# Supplying the installed population with a support selector

This is a conditional reduction of 2.1.6.9. Names refer to the
Uniform2752Nonce files on cbc5f1334. Use the Shot of ReaderPhysicalTrial
and OnSupport of ReaderPhysicalSupport. The two new premises below
are properties of specified trials. They do not assume an installed
population bound or a change of law.

## Freeze the table before taking a trial

Replace Count.Vectors by a structure with fields

    data : ∀ p, Width.Labels (width p) Alphabet
    eligible : P → Paid → Prop

Use L.data p wherever the old vector was evaluated, and use
OnSupport (L.eligible p) (L.data p) as the defining predicate of
success witnesses. Change all choices, including the one used to
read requests, together. In ordinaryVector take data exactly as in
VectorRanks. Define eligible by a fixed function of D, the raw
table t.val.2.1.1, the seed (rows t).seed and ordinaryHash t. This
function may quantify over upper prefixes but may not use the
installed menu. Thus for two row families with equal seeds, the
enriched ordinaryVector agrees pointwise by substitution. No
uniqueness of an upper prefix is necessary for this equality.

In particular all of these updates leave the vector unchanged.

* grantInput updates hide. examinedInput updates the examined
  field. vectorSource changes cache and adds extraRecorded to
  recorded. MenuSource.build replaces input. None updates seed.
* scanInput changes signing.pair and input.keep and fixed.
  returnInput changes signing via Source.install. No seed changes.
* poolInput projects row unchanged. initialVector takes that
  projection and uses the original member.

Consequently the vector at the end of the grant construction reduces
to the one used in building its requests. VectorCache still has
Uses by reflexivity and RecordsLeaf by the right injection into
recorded, with witnesses p and r as in vectorCache. In particular
extraRecorded depends on the **new** activity but activity does
not depend on extraRecorded. This checks the absence of that cycle,
not the existence of an eligible witness.

## Two precise premises

Use R for the actual sourceRows, B for installedDraw R Q sites back,
w z for runTrial R Q sites back inside z and t(z,u) for
indexAt R Q sites back ⟨z.1,u⟩. Write L(z,u) for ordinaryVector R
at this member. Let A(z,u,p) be activity of its supplied cache,
equivalently of the supplied menu. Require

    ∀ z (u : B.usable z.1) p j, (w z).AtPlace j p → ¬ A(z,u,p) →
      ∃ (x : Paid) v t, x.sk = (w z).sk ∧ x.h = (w z).h ∧ x.p = p ∧
        ReturnedOffer x v t ∧ (L(z,u)).eligible p x

and the Controls conjunct of LiveData.control with its exact binders

    ∀ y z (uy : B.usable y.1) (uz : B.usable z.1) p, base y = base z →
      (∀ q ∈ D, Away p q → (w y).h q = (w z).h q) →
      ∀ r, r ≠ p → A(y,uy,r) → Controls L(y,uy) L(z,uz) r.

For the first, atPlaceOffer produces x,v,t with even an extra
Arrived proof. Prove eligibility of that very x (2.1.6.6.2).
At ranksOfVector eliminate the place equality, apply
snapshotOfReturned to the returned proof and take the reading
with x.sk and x.h. This gives Shot with the identical x. Rewrite
these two projections by the supplied equalities and apply congrFun
four times to inactiveVector at o, sector, degree and rank. This
proves the OnSupport equality even without using the presence proof.
Apply the revised extract. The subsequent rewrite by the inverse
replay equality in ranksOfVector concerns Extracts at L.data p,
not the chosen witness, so its argument with zEq, arg and words
is unchanged. Thread this premise as a separate argument from
grantPopulation to vectorPopulation and ranksOfVector.

For the second, use 2.1.6.3 with the still required input comparison
and eligibility transfer. Put this conjunct in GrantData in place
of trace, adding inside as a parameter. Construct LiveData directly
at examinedInput (grantInput input) with examinedReads. Its visits
are examinedVisits. Copy profile, cap and fields. Pair the supplied
Controls with the old grantTrace.hidden proof. Indeed fields gives
equal profile and cap by rewriting the two base values to one,
and memberHide supplies the last rewrite for grantHide. Apply
liveSource with the existing secret and keyAt. This bypasses both
Certified and TraceData.live. It does not require right activity.

## Place the quantifiers at the final rows

For poolPopulation specialize both premises to poolRows rows rules hb,
the given back and u, base z = (u.index z).1. The proof of fields
in poolFields still uses memberRaw and memberTape followed by
u.tapeAt. None of these equalities uses trace. Supply the second
premise there and pass the first separately. At completePopulation
move the premises *after* b and u, next to top and prior in the
conclusion. The same poolReadout witnesses work because its only
new use is in the consequent. Alternatively require the premises
for every b and u of the indicated types, conditional on top and
prior, and specialize them inside the lambda.

At scannedPopulation instantiate this requirement at scanInput rows.
At selectedPopulation and readerPopulation instantiate it at

    scanInput (returnInput rows rules (bank a Q) Q).

Then the draw is definitionally the one on selectedRows. In
particular one never transports a statement about usable trials
through a change of signing. Only the earlier vector equality is
transported. The universal version permits using scanOfMembers
and returnPrior for these very witnesses. Both premises must be
proved for the final rows, as must Room and SupplierEvidence.

For SupplierEvidence keep the quantifier over members. In its
proof fix t and unfold returnSource. This supplies the compiled
menu of scanRows, seed, ordinary hash and raw data defining the
reference selector. Prove ShotTransfer and HeadAgreement for this
specific source, with arbitrary Fits trials. Fits alone for an
abstract Source does not supply selector provenance. In particular
the two trials need not be indexAt witnesses and need not share a
secret. The separate one-sided replay of section 2.4 must start
from this fixed reference for each trial. Once SupplierEvidence
holds, returnsOfShots, returnPrior and ReaderAllowance.inputs can
be applied as before.

This isolates the remaining law checks. Reprove Room on the changed
plan, the two trial premises above and the two SupplierEvidence
fields. No old cache cardinality, successful branch, release event
or room bound is transferred by the equality of seeds.
