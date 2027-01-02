# The concrete chain schedule preserves the installed column source law

Fix a column key (sk), its installation seed, and its raw coefficient
ticket (b). Let (D) cover the run domain and the installed coefficient
requests. Use the actual finite four-layer schedule `finiteSchedule`
on (D). Every installed coefficient request has no chain class:
it is a PRF packet, and `cls_prfL` gives the required classification.
The finite schedule therefore fixes every coefficient coordinate's
reply through all its steps. If (P) is its full placement permutation
of ordinary tables, gathering the installed coefficients of (P(x))
thus gives the same result as gathering those of (x).

The installed table fibre for (b) consists of all tables whose
gathered coefficient words equal (b). The permutation (P)
restricts to an equivalence on this fibre, using the equality above
for both (P) and its inverse. Split an ordinary table into two parts:
its installed table at (b), and the original words it had at the
overwritten coefficient coordinates. The inverse keeps those
original words on the coefficient coordinates and the installed
table's words off them. The first inverse equation follows from
installation leaving all other coordinates alone. The second uses
`recover_install`: the installed component already has raw ticket
(b), and its words off the bank are unchanged by the inverse.
This is a bijection on the full finite table space, without dropping
the multiplicity of the overwritten inputs.

In the split coordinates apply the restricted (P) to the installed
component and keep the original overwritten words. Conjugate by the
split to obtain a permutation (pi) of original ordinary tables.
Installation at (pi(x)) equals (P) applied to installation at
(x). As a consequence, for every rational observable the uniform
mean after actual chain placement of the installed table equals the
uniform installed source mean, conditional on this raw ticket and
column. The same statement holds jointly with independently sampled
signing coins by applying the identity in each coin fibre.

This is the chain part of the physical marginal in
`ReaderPhysicalLaw2752`. A naive commutation identity applying (P)
to the uninstalled ordinary table would be stronger and need not
hold: a schedule may read a coefficient value before deciding which
two chain addresses to swap. Replacing that coefficient before the
schedule can change the swap. The conjugated permutation instead
uses the installed answers to decide it.
