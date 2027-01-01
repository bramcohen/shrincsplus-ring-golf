# R.14.1 — a repeated seed word breaks allRows

The witness proposed in Carbon3ReaderHyp2Kernel §1.3 at f9d2350a51
takes physical to be the restriction of Ordinary.installedGate.T on
all rows. That choice fails before the posterior congruence step.
This concerns the witness, leaving the existential ColumnLaw open.

All numerical fields below are measured by inspecting the packet and
gate definitions at 752b4c1cabb80f68be7993ab50bab8ba8622f7c9.
The cardinality comparison is an exact deduction.

## Two addresses

Fix a column, with key sk. Choose a location l with row Bottom.row45
and degree 35, fixing any legal remaining indices. For x equal to
0 or 1 let

    c(x) = (l,x,0)
    q(x) = deepQuery c(x).

Both queries are in D by bank a Q applied to Bank.included rfl
(as in Uniform2752NonceSupplierBlocks). They differ by encode_eq
and cell_inj in ReaderInstalledDecode2752. For **every** ordinary
record O in this construction the AllSites field makes the first
test in kind false, and the row and degree make the seed test true.
Thus decode gives deepAt O.Δ (q(x)) = some c(x). Neither query
is Salt or an installation request. Their low byte is 231 by
deep_low and encode_eq, whereas Salt requires 2 and request_low
gives 1.

Unfold Ordinary.installedGate in SignLogInstalledGridGenuine2752
and placeT in ReaderPlace2752. In the deep branch the prescribed
test fails because kind is seed. The result is Ordinary.answers.
Its deep branch tests only the last operand for zero. Consequently

    physical e (q(0)) = S_e l = physical e (q(1)).

This computation never tests Gen. In particular installed_seed,
which assumes Gen, is unnecessary for this equality.

## Failure of the count

Take any row in the nonempty population and replace its ordinary
table by h with h(q(0)) = 0 and h(q(1)) = 1. Keep the tickets,
prefix and slot. This is a row of the full product Rows regardless
of freshness. Set c to its coinAt and y to its originalAt in this
column. By SignLogInstalledGridPool2752.source and untouched,
y has those same different values. The original fiber at (c,y)
has cardinality at least one. The physical fiber there has
cardinality zero. This refutes allRows even if the joint auxiliary
marginal is exactly uniform. No live witness or decoder choice is
required.

The same distinction matters at L1. A seed cell at an operand x
different from sk.toNat / 2^128 is free. Indeed FreeDeep holds by
the seed disjunct and Gen fails. Salt and Coef fail by the low
byte, and the candS calculation in seed_gen gives x for this
packet (substitute the key with upper half x in that calculation).
Use mem_Ndeep, left union membership and the Nfree filter.
Thus at least one of the displayed addresses is free. The proposed
physical reads S_e l there with no reason to equal h there. The
count contradiction above avoids needing to prove any particular
row live.

## A replacement for the count argument

For all rows define physical by starting at originalAt and
overwriting **only** the genuine seedCell sk l for seed locations
and saltQuery sk m, restricted to addresses in D. Write the
corresponding S l and salt m. The seed map is injective by
cell_inj and encode_eq, the salt map by saltPayload and saltWire.
The low bytes separate both ranges from each other and from all
requests. All overwritten addresses are genuine by seed_gen and
saltWire. Consequently phys_on_A follows by the filter and
untouched (requests are also genuine by request_gen). For fixed
decoded data and raw ticket, this table commutes with overlay on A
pointwise, since all writes are off A.

For allRows fix every component except h and the decoder slot.
At fixed h, partition slots by the pair (S,salt). Summing dk.count
over all other fields gives the same multiplicity for every pair
and every h. In Carbon3PosteriorKernelR13 §5.3 at 0193e4ac51,
stop the marginal calculation before summing salt. The posterior
sum is one independently of salt, leaving exactly

    dk.N / (card (Loc → BitVec 256) * card (Message → BitVec 256))

slots per pair, computed in the rationals. On triples (h,S,salt)
exchange each overwritten table coordinate with the corresponding
auxiliary coordinate. These disjoint swaps are an involution.
The originalAt of the transformed triple equals the replacement
physical of the starting triple, and the coin is unchanged.
Sum with the constant multiplicity, then sum over fixed components.
This proves the count equality for the replacement.

The replacement needs a separate fixed proof off the mask.
It suffices to show that the ordinary background there agrees with
the row hash away from requests and the two overwrite ranges, and
that any additional genuine cells there retain this background.
Use O.deep and O.gates for prescribed cells and Ordinary.off for
the unmodified installation. The overwritten reads themselves
follow from installed_seed and installed_salt. This identification
and the later decision, carry and mask stability arguments are
gaps. No changes to the gate or to its free completions are needed
to state the replacement.
