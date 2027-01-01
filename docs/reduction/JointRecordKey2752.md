# Record keys at the replay interface (6.2.2.10)

For M and active roots I fix a fallback label e. Store a plan p
and a total assignment L with proof L j = e off p.present.
No source, draw, replay witness or equality proof is part of the
observable key. The map to (p.terms,L) is injective: two plans
with equal term vectors differ only by proofs, and the remaining
component is a subtype. This also supplies a finite enumeration
when the underlying types are finite.

Normalize an assignment by the conditional on membership in
p.present. On two keys with equal term vectors, the plans and
hence present sets agree. Equality of their labels on that set
gives equality everywhere by the fallback rule. This is exactly
Histories.unique and yields a Histories constructor for any
finite set of normalized keys supplied with replay sources,
nonnegative base charges and the specified plan. Keep the
support set explicit so invalid assignments require no charge.
A source outside support can always use the empty head set and
identity tail. There is no choice of a representative draw.
