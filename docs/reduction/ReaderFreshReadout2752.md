# One fallback for physical placement and the final pool

This is the conditional application for 4.7.5.2.4. Use the installed
grid sources and Uniform2752NoncePoolReadout at b15134d40. Keep
the direct predicate of NonceFreshCarrier2752 at 12c774beb. The
following implication applies to either predicate. It removes a
potential choice mismatch between Template.realize and poolReadout.

## 1. One pre-exchange witness gives both results

In the namespace and opens of Uniform2752NoncePoolReadout, writing
Sampling.source by its full name to avoid ambiguous lookup, use

~~~lean
theorem joint_readout {Ω V E : Type} [Fintype Ω] [Fintype E] [Nonempty E]
    {n : ℕ} {D : Finset Query} (B : Draw Ω Empty V n D)
    (a : Adversary size) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (p : Half → Half → Ω ≃ Pool a D E)
    (table : ∀ w i j, B.before w i j =
      Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.source
        a D E installationSeed sites (key i j) (p i j w))
    (coin : ∀ w i j, B.coins w = privateTape a D E (p i j w))
    (free : ∀ i j, B.freeData i j) :
    Nonempty (∀ i j, Physical B a installationSeed sites i j) ∧
    Nonempty (PoolReadout B a sites E)
~~~

At i,j use physicalOfPool with p i j and the corresponding
table and coin equations. This gives the entire first family.
For the second family choose ρ i j by Draw.free on free i j.
The PoolReadout equivalence is (ρ i j).trans (p i j).
At w the first equality from free, reversed, changes lastTable
at w to before at ρ i j w. Use table there and unfold source
at SignLogInstalledGridPool2752:158–159. Likewise the reversed
coin equality from free and coin at the same point give the
last field. This is forward composition. BeforePool2752 uses
the inverse because it starts with lastTable. Neither use
permutes the points on which the actual pre-answer source
and lookup tests are evaluated.

## 2. Generalize the member predicate consistently

Set E₀ = Rows T a D R and fix U : E₀ → Prop. In the direct
application U e means usable (F (T.key (leaf e))) with leaf
from ReaderForwardTickets2752. Its raw and private projections,
ordinary table and prefix remain those at e. Fix P : Template Empty V U
on {e // U e} before taking any spare. Its gate, layer, tree
and labels use one compiled record at that member. Use the
same service at the actual query horizon n = Q−6. The following
are replacements within SignLogInstalledGridCarrier2752 and
its users, not assertions of definitional equality to old ready.

* Lines 102–119. Replace the predicate in the type of P and in
  Member by U. Define the free block over both halves and this
  subtype as there. Take W = Fin (width P.block) and use
  width_pos. Both the table and W are absent from U.
* Lines 121–149. Keep the original product space and flatten
  equivalence with this W. Define usable at w to mean
  U ((P.flatten n w).1.1). Use the corresponding subtype for
  Live. Then link identifies its points with a U-member, a
  table, one W and a tape. The forward map flattens backwards
  and copies the member proof. The inverse projects back and
  uses the supplied proof of U. The two composites recover
  every field by the product inverse laws and subtype
  extensionality. No proof about the old ticket is needed.
* Lines 149–177. Keep expanded as there except for usable and
  the domain of link. For before_eq split on U at the very
  first row of flatten. Both conditionals use this same test.
  In the live branch evaluate at each q in D and apply swap_read.
  The dead branch reduces to the same fallback b.
* Lines 178–203. Use the new U-members in Extras and in arrange,
  and compose arrange with the new link. The words equality
  uses decode followed by its inverse and swap_twice. Tape and
  private-coin fields are projections. The plan follows from
  P.hd and P.hk on that member because the free update leaves
  the underlying families unchanged. This proves free for
  joint_readout. The product rearrangement poolIndex at
  lines 204–215 still has exactly the same factors.

## 3. Supply the one pre-exchange witness

The physical input still required is P.prescribed on U using
the actual coinAt and originalAt. For each pair of halves,
coin tape c and table y, it compares the total weight of the
U-member cylinders with the full supply of original (c,y)
times card (Tables D). Use the actual normalized record and
overlay proof of ReaderPoolLaw2752 §§12–13 on these very
members. A statement only for the previous predicate cannot
be substituted by matching the total number of usable rows.

Apply the already generic Template.room_of_prescribed at
SignLogInstalledGridCapacity2752:151. If using supply_eq,
rewrite only the original supply on the right as in
room_of_fixed. Its left-hand subtype in that specialized
theorem still uses eligible. Use the generic lemma directly.
The active predicate in the resulting Room is U on the row,
independent of both coordinates of Choices.

For each column apply fillFallback to this Room and choose
π i j on LocalPool. Use exactly one function

    b w i j = originalAt T a D R installationSeed sites (π i j w).1 i j

everywhere. Put B = P.expanded n b. For joint_readout take

    E = Tickets T.p × R × Tables D × Tp n × W
    p i j = P.poolIndex n (π i j).

These factors are finite and inhabited by tickets_pos from
the leaf law, the nonempty decoder and prefix factors, default
tables and tapes and width_pos. At w write v = (P.flatten n w).1.
By before_eq the left side of table is the local draw before
at v. If U v.1 holds, the placement identity of fillFallback
at ⟨v,h⟩ gives exactly the original table at π i j v. If it
fails, the definition of b gives the very same result. Expanding
poolIndex identifies this output with source at p i j w. The
coin identity is preservation of coinAt by π. Apply §1.

## 4. Downstream uses

Use B with this b in all premises of physical_transfer,
gridBounds_of_place_pop, the source and lookup interfaces.
For the menu and lookup choose a member by the fresh count
and lost_small in ReaderJointAssembly2752 §6, then use the
decoded leaf, including the same projected ordinary words.
Use ReaderForwardTickets2752 for the leaf count before adding
the independent table, spare and suffix. Apply ReaderIndexedTransfer2752
with this link and the same pre-answer draw. For the source use
the original column index and its actual decoded ticket through
the support, prefix and grant tests. Use the PoolReadout projection
only where the last table and coin equalities are requested.
Neither π nor ρ is a pointwise identity of histories. The full
off-mask score bound and the source and lookup witnesses remain
required. Replace the old ready equality by the displayed U
test in every intermediate wrapper that mentions it, or use
the direct arbitrary-usability call as in NonceFreshCarrier2752.
This application proves no equality of old and fresh masks,
and makes no claim of a compiled replacement. The physical
premises and all prices remain unchanged.

## 5. Keep the witnesses when comparing their indices

FreshReview2752 at cbd51b0f6 correctly distinguishes the two
Nonempty conclusions from a relation between chosen witnesses.
If that relation is needed, strengthen joint_readout by keeping
its exact binders through free and replacing its conclusion with

~~~lean
    ∃ h : ∀ i j, Physical B a installationSeed sites i j,
    ∃ r : PoolReadout B a sites E,
    ∃ ρ : Half → Half → Equiv.Perm Ω,
      ∀ i j w,
        B.before (ρ i j w) i j = B.lastTable w i j ∧
        B.coins (ρ i j w) = B.coins w ∧
        r.pool i j w = p i j (ρ i j w) ∧
        (h i j).index (ρ i j w) = readIndex (r.pool i j w)
~~~

Choose h by physicalOfPool on p, ρ by Draw.free and r as in
§1 using that ρ. The first two conjuncts are the specification
of ρ. The third holds by the definition of Equiv.trans. For the
last, physicalOfPool assigns readIndex of its argument as the
index at SignLogInstalledGridIndex2752:78–81. The third equality
therefore proves the fourth. Projecting h and r separately gives
the original conclusion. There is no deduction from independent
choices back to the strengthened statement. For example two
permutations on two points with constant observed table and coins
can have identical observation laws yet disagree on both indices.
