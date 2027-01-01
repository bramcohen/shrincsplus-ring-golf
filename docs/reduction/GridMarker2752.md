# Eliminating an auxiliary marker witness

The fixed-array converse in ReaderGateSuppliers2752 §5 at dd42e9cdd
is false. There is a different exact equivalence at the existential
interface of ReaderPopulation2752:209–290 at 339386afd1. Its Kc
occurs only as a parameter, in the launch and block hypotheses,
and in the internal application. It is absent from the conclusion.
This permits simultaneous replacement in both hypotheses.

## Exact scalar statement

Use the opens and namespace of Uniform2752NonceReaderInputs at
5c2f51105, inside ReaderAllowance. Define no second count.

    theorem inputs_iff {Ω : Type} [Fintype Ω]
        (live : Ω → Prop) (star mid : Ω → Half → Half → ℚ)
        (I : Ω → Half → Half → Prop) {ε : ℚ}
        (mass : (Fintype.card {o // ¬ live o} : ℚ) =
          ε * Fintype.card Ω) :
        Inputs live star mid I ↔
        ∃ k : ℚ,
          (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
            ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
              119808 * Short2755.Windows.floorQ * k ∧
          119808 * k ≤
            (∑ o, ∑ i, ∑ j, star o i j) +
            119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
            3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128))

From Inputs choose the sum of count live star mid. The first
projection gives the first inequality. The second is equality
by total live star mid mass in Uniform2752NonceAllowance. Conversely
unpack k and apply inputs live star mid I mass to its two proofs.
Explicitly, total says the upper bound on 119808 k is 119808
times the sum of count. Cancel the positive factor. The launch
right side is increasing in k since floorQ is nonnegative. Use
row separately at each exterior for the second projection.

## Block witness equivalence and specialization

Replace count in both conjuncts of Inputs by an arbitrary rational
array and existentially quantify that array. Inputs gives this
existential with count itself. Conversely sum the block inequalities,
commute finite sums and the constant 119808, and apply missed live
and mass to the exceptional indicator. Taking k to be the sum of
the proposed array gives the scalar right side above, hence Inputs.
This direction also works on an empty population. No division by
the population size or choice of a distinguished row occurs.

For the actual installation first obtain the common physical
population, ε and mass. Use NonceGridBounds2752 at 5c2f51105 for
the physical aggregate charge and launch bound on the same issue
event. Apply the reverse implication. At gridBounds_of_place_pop
set Kc to ReaderAllowance.count Us star M and use both projections
of Inputs. Leave G, I, M, star, the fee, the physical distribution
and every other argument unchanged. Supply hε separately. Use the
block placement theorem of ReaderGridPPop2752:38. No aggregate-only
wrapper needs to enter that environment.

The example with the entire allowance on the second exterior
and all markers on the first still violates the block inequality
for those physical markers. The replacement array moves the
allowance to the second exterior while preserving a sufficient
total. This argument is unavailable if a consumer also asks for
pointwise identification of Kc with the physical array. It gives
no construction of G, no launch bound from scratch, and no relief
from the premises of NonceGridBounds2752.

This proves the existential converse for the choice of route in
NonceGridBlock2752 at b15134d40. Use the call at line 287.
The assembled wrapper at line 146 also binds the count to kcOf
of a particular witness. The replacement argument does not
supply that extra identity.
