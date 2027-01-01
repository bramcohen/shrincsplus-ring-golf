# Audit of one-sided operand recovery

Conditional pass for NonceLiterals2752 at
`1282640ea075472d7277476a5817d7d7980063c8`. The arithmetic
interface suffices. Its inputs include the identified ordered
operands at the actual uncharged reads. Equality of hash outputs
alone would not supply them.

## Three quotient equalities

Use w for decoded fields and v for the actual issued wire.
For each path index i, take u,n from IssuedOperands.path.
The inverse of path_value gives the decoder field as the
quotient of its opposite. Substitute n and compose with the
inverse of the issued equality. This uses the exact pathQuotient
of VerifierPathDigits. The non-power-of-two case retains a
separate high digit. Plain division by the modulus there would
not implement the claim.

The identical equality chain with leaf_value uses screen only
on w. At the top apply top_value, then combine just the final
two divisions using Nat.div_div_eq_div_mul with dividend n / 2^19.
Retained.terminal has exactly that quotient on the opposite side
x.across at width 128. The along argument can be reflexive.

In ReaderVerifierRelease.Fields the last three constructor
arguments occur in order top, leaf, path. Supply the first seven
in the order salt, guard, mate, upper, lastTip, leafNonce and
ringNonce, with exactly the three Ends projections in
ReaderWriterFields.Literals.fields. This proof does not construct
Common or require a passing verifier on v.

## Indexing the physical sources

For any i : Fin 36, Earlier.source_at in SignOwnerPathInputs
already supplies a source for siblingAt. In Offer.actual use
that very source to get the value of the common Opp at i.
The second conclusion gives the path of the actual tail.
Opp.fields then projects by Wire2752Sig.pathField to the
required pathQuotient by reduction. If the traversal instead
presents another Source witness, Earlier.source_eq identifies
its node with siblingAt. Uniqueness of the derivation is
unnecessary. The cursor is 35 minus the number of ordinary
edges already consumed. After the last edge carry the consumed
count 36, since truncated subtraction alone would leave cursor
zero and could not distinguish the last and exhausted states.

The upper half-open ranges are [46,67), [67,89), [89,110)
and [110,132). Their total is 86. The last entry uses
Retained.topLast at physical field 133, leaving 85 marks.
KeptHead.quotient supplies four leaf equations. For the lower
guard the full submitted operand at cut 34 can have bit 128
set. Only at cut 35 does equality with the recovered low seed
force that bit to zero. The ring implication also requires
identification of the selected examined nonce. These are
separate descent inputs in PlayerDescent2752. Agreement of
grants is insufficient.
