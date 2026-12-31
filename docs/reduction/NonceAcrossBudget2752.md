# Two good runs and their actual exits

Specialize ReaderPhysicalSynthetic2752 to the existing SuccessAt,
which includes the left Typed proof and PairedHit. Keep that
witness in the success branch even when only the Back values are
needed by the caller.

~~~lean
def AcrossBudget (x : Paid) (g : Hash) (a b s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u v i j, good x.h ownerStop (.leaf x.p) s u i ∧ good g ownerStop (.leaf x.p) t v j ∧
    ((Back x.caller u 0 ∧ Back x.caller v 0 ∧ i+4 ≤ L ∧ j+4 ≤ R) ∨
     (SuccessAt x a b u v ∧ Back x.caller u 1 ∧ Back x.caller v 1 ∧
        i+84845 ≤ L ∧ j+84845 ≤ R))
~~~

Increasing L and R preserves the same witnesses. Prepending a good
path on each side adds its length to the corresponding allowance
by goodTrans. Only the two bounds change in either disjunct.

AcrossWithin takes a scalar B and the two allowances
B + 40*slots s + credit s and B + 40*slots s + credit t.
For an OwnerWalkFor x.h g of bound n the stable words give the
same left slot count and both credits at the end, so a tail of
bound M with M+n ≤ B suffices. AcrossSmaller quantifies over
M < B, Held a b and BoundaryFor D. Apply it after a positive
length walk by the Held lemma. Strong induction on B gives the
result from a step taking AcrossSmaller at B. Start with mixedHeld
and the mixedStart seek, apply initialRank at the left front, and
rewrite the left slots and both credits by FreshCounters.amount.
Both allowances fit 666311421.

For SeekingFor at a nonroot full frame use equal limits and end
pointers. The two fullMiss proofs give steps of length five
with unchanged memory and MissSite at the common caller. Use
OwnerWalkFor.ordinary, then MissSite.dry at x.h and g with empty
logs for good, keeping the two Back zero proofs. This costs
5+3+4 per side and fits by Reserve.floor. The last seven units
also handle any paired MissSite directly.
