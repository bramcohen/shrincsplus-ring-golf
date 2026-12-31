# One suffix table per last age for the sparse minimal witnesses

At 027fe2d842 the seven InteriorBandSieveMinimalTable sources cost
459,837 B. Their 299,585 B charge from the frozen inventory remains
inside FrontStatus. They are disjoint from BinsData and AggData.
Keep their imports available through MinimalLookup and retain all
seven tab_ok checks, including the bound 100000.

## Shared suffix induction

Use the following interface in Uniform2752InteriorBandSieveMinimal
with the SieveRef definitions open.

```lean
def sharedTabs (z : Nat) : Nat → List (List Tab)
theorem sharedTabs_eq (z n : Nat) : sharedTabs z n = tabsFrom z n
def sparseRoot : Nat → Nat → List (Nat × Nat)
def replayMinimal (z : Nat) : List (List (Nat × Nat))
```

For zero return []. For n+1 let T be the single recursive result for
n and prepend states z T (NA − (n+1)) to T. Induct on n. Both zero
clauses return []. In the successor case substitute the induction
hypothesis at both uses of T. This gives the defining successor clause
of tabsFrom. Bind sharedTabs z NA once and apply the rootTri fold with
this table to all seven first ages. For each of its three components
the fold is identical by sharedTabs_eq. Store the lists in order 3a+e
for a < 7 and e < 3. The original tab dispatcher handles the remaining
inputs, including e = 3, without aliasing the next first age.

The independent replay uses the same state transitions but combines
duplicate priors. For a valid transition to j from a noninitial arc l,
the tests imply l < j, lo l < lo j and hi l < hi j. Thus hi l + 1
occurs among the priors of j. The root uses prior zero. Equal priors
at a fixed arc and flag evaluate the same val against the same suffix,
so choosing one copy agrees with lookup. A component e contributes to
min(k,e) for an arc of age k by the three cases of push. This explains
why the script can sum by destination while the Lean supplier reuses
states without merging anything.

## Sparse extraction

Set B = 2^72. For x > 0 take j = floor(log2 x / 72), c = x div B^j
and r = x − c B^j. Then B^j ≤ x < B^(j+1), so 1 ≤ c < B and
0 ≤ r < B^j. Prepend (j,c) and recurse on r with one less fuel.

For x < B^n and fuel n the result satisfies WF n and encT equals x.
Induct on n. At zero x must vanish. At a successor zero is immediate,
and otherwise j ≤ n. Apply induction to the remainder with n fuel.
Its indices are strictly below j by the same leading-index inequality
on the first remaining term and strict decrease thereafter. Thus WF
holds after prepending. The encT equation follows from c B^j + r = x.
Use 100000 fuel. The largest of the 147 root components has 306515
bits, so at most 4258 digits suffice. No proof depends on that measured
maximum or the supplier being faithful. In each table namespace retain

```lean
def tab : Nat → Nat → List (Nat × Nat)
theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧
    pick e (rootTri 5 a1) = encT (tab a1 e)
```

with 5 replaced by that module's last age. Use eval% only to materialize
the candidates. The original kernel comparisons enforce both conclusions.

Run python3 -I -B docs/reduction/scripts/MinimalReplay2752.py. It
regenerates all 69 arcs and compares all 147 ordered lists with the
pinned sources. The nonzero counts by last age are 5376, 1016, 2631,
4224, 5021, 5429 and 5376, totaling 29073.
