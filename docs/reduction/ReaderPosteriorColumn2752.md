# R.14.1 on the normalized posterior rows

The normalized posterior is at 819187013fa904b99f26ed054a5e93f018593824.
The all-row construction and the two live links are at
705bf85c69072c3b5e997ceb137acf358205a255. The paid population and
winner signatures use the same signing input on bundle-0101e at
ba5397738.

## Statement on the reader's row data

Fix the signing input, adversary, query bound and the R.13.2.2 carry
reader. All probabilistic objects in the column statement are fixed
from these inputs.

```lean
D := PopulationScope.domain a Q
hb := PopulationScope.bank a Q
book := fun r (_ : isQuarter r) => hb (Bank.included (q := ringQuery r) rfl)
present := fun rm : Salt × Message => PopulationScope.messages a Q rm.1 rm.2
sites := PopulationScope.sites a Q
C := paidBase hb input
F := LogRows.failure hb C
T := posteriorTags hb input readCarry a
dk := posteriorDecoded hb input readCarry book present
fresh := fun e : Rows T a D (Fin dk.N) =>
  posteriorGood hb input
    (phiShift D book (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1 e.2.2.1)
same := posterior_same_base_count hb input readCarry book present a
R := Tp (min 4 (Q - 2)) × Fin dk.N
base := fun t : DirectColumn.FixedTickets T a (Tp (min 4 (Q - 2))) => t.2.1.1
```

Let `d : DirectData (Member F T a D R)` and
`f : OwnerInputs (Member F T a D R)` be the reader's data. The
all-row mask M is `DirectColumn.allRowMask T a input hb X b` for
the point owner X and base menu b. Its stability and genuine
exclusion are `allRowMask_stable` and `allRowMask_safe`. Use the
following statement with these fixed definitions.

```lean
theorem posteriorPinnedColumnLaw
    (link : DirectColumn.Pinned T a Q dk base F fresh same X b d f) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    Nonempty (ColumnLaw (directPlan hb Q sites (winnerOrdered input d f hb Q))
      (coinAt T a D R) (originalAt T a D R installationSeed sites))
```

The `Pinned` witness supplies the two live links. Its fields are the
seed and salt equality on the matched reader row, two fixed reply
equalities, and four equalities with the base menu. The exact
`flat : Marginal.Flat (posteriorKernel hb input readCarry book present)`
proof is `posteriorKernel_seed_salt_mass hb input readCarry book present`
since Flat sums the last three product coordinates. In particular
the kernel used by M is the same one used in the row counts and
matching. Apply `DirectColumn.orderedColumnLaw` with flat and link.
Its use of the full coin-preserving lifted permutation proves the
count on the full population. Use `winnerColumnLaw` on the resulting
ordered law. The two transport equalities needed for the winner
plan are precisely `winnerMask` and `winnerFixedTable`.

## Statement on the pinned recipe

There is also a recipe-level corollary with the same definitions
and a conclusion on `d' := pinData T a Q dk base F fresh same b d`
and `f' := fixedReplies X f`. It has no link proof argument.
Apply `DirectColumn.concrete_columnLaw` with flat, sites, and same.
Here the row seed and salt are assigned from the matched decoder
slot, the four menu fields from b, and one and two from X. The
seven `Pinned` fields follow by reflexivity. The conclusion is
`ColumnLaw (directPlan hb Q sites (winnerOrdered input d' f' hb Q))`
with the same coin and original installation.

The recipe changes the input row data. Applying the corollary in the
reader needs the reader row construction to use this recipe, or a
proof of the corresponding live links for its existing data. For
example, given a row that retains its preexisting salt, `Flat` alone
cannot identify it with an individual matched slot. The comparison
uses the salt word equality at that slot, not aggregate counts.
The actual carry reader and its panel identification are R.13.2.2
inputs to this specialization.
