# Tail sums and certificate card readiness

## InteriorHistory §11 at a5c0b22320

Verified against Core.tail and tailCell. Folding over range n from
(xs,v) with update (ys,w) ↦ (ys ++ R(i,w), P w) gives polynomial
P^n v and first-component bill

    bill(xs) + ∑ i<n bill(R(i,P^i v)).

Use range_succ, foldl_append and additivity of map followed by sum.
The inner fold starts with the empty list and current outer polynomial.
The outer update uses step on its own incoming polynomial with 15,1,
discarding the inner final polynomial. Thus cell (c,m) sees A^m(E^c v₀).
Support zero still has one inner iteration at m=0.

Retain the gate T.k ≤ c ∨ K.small ≤ m. If it fails the bill is zero.
Otherwise take before zipIdx, giving min(length v,T.after+1) positions.
Keep h iff the coefficient is nonzero and c+m+forced−h ≤ T.hi using
natural subtraction. List induction evaluates filterMap by adding each
option bill with none worth zero. Divisibility is needed only for the
scaled interpretation. No step replaces a list by its image set.

## CostTasks at e6a6c50063 against baseline 1803e617e

I checked tracked sources and the inventory. The private excluded
originals and ranked TSV were not part of this review.

### Common setup

Supply the private input identifiers, per-pilot staging command and
manifest, including how the queue sees generated sources at the SHA.
Distinguish baseline counters from pilot generation. Include lakefile.toml
registration for helpers and deletions. B3 removes explicit roots.
Give expanded module lists as shell arrays and pass "${MODULES[@]}".
An unquoted scalar containing two space-separated module names is one
argument in default zsh.

### Decisions needed before transcription

* **P4 and P5.** StepB1, StepB1b and StepB2a publish cSub_eq_3_0
  through cSub_eq_3_191. StepB2 has private 192 through 255. Keeping
  all public statements retains the first 192 dense equalities.
  Exempt them or move compatibility proofs outside the measured
  closure. Specify the slot vector, directory miss value, validator,
  slice ranges and lookup lemma parameters. Preserve x and y in
  addresses even when caching rawOffers by x+y.
* **P3, P5 and P6.** Give the import graph and names for per-date
  WF. StepG imports Defs. PGuardQ12 cannot mention cell aliases if
  Defs imports PGuardQ12. State the shared bank and lemmas directly
  on stateByRank9, then project aliases in the cells. For the date-3
  pilot specialize StepG at 4. Before P6 rollout remove that import,
  publish one WF theorem per date and link each step to its successor.
  Specify checks for unsupported ranks and fast-path failures. Fix
  the P5 flat repunit at 51 digits and the short-list branch at
  each requested shift.
* **L1 and L2.** Specify where eval builds the cache and how the pure
  F closure reads it. Give key enumeration, miss path, packed accessor
  and a checked test lifting to Tree.test. Stage5 needs subtree proofs.
  Changing q5 alone leaves those checks. Bind p=num 16 j and D=den 16 j
  explicitly for 1≤j≤10.
* **L3.** Fix hit/miss return type and unequal-key fallback. Put
  earlier-stage imports in later stages outside the generic helper.
  Use fresh private names for local A2,A3 and prerequisites to avoid
  collisions with Join. Name the four children per stage and specify
  integration with L4 on misses.
* **L4 and L5.** Give record and directory checks and the theorem
  lifting a batch to each subtree. Check unscaled components since
  equality at one multiplier cannot justify reuse at another. Include
  t=k+a+c, rem=min y (q−t−x), min ty rem and ty≤y. Fix the partition
  and shared producer. L5 arithmetic is sufficiently specified once
  this interface is fixed.
* **B2.** Name the mask source, array shapes, boundary source and
  fallback. Give an acyclic module graph for one parent versus the
  descending chain. B2 and B3 share Run28B4 and Done. Specify combined
  replay order and ownership of importer edits.

### Smaller clarifications

* **P1 and P2** have sufficient mathematical instructions. Include
  helper targets explicitly. P2 uses field 3 = top from padding for
  the first comparison.
* **F1 and F2** need explicit staged block and tree dependencies,
  the numeric consumer names and whether F1 alone uses original F2.
  **F3** needs the remaining consumer map and **F4** the consumer
  or an explicit producer-only exception. The substitutions themselves
  are determinate from the stated patterns.
* **B1** should separate B9 pilot from B7 rollout including tracked
  28 L and W modules. **B3** needs the deletion/import/root manifest
  preserving X gaps. **B4** needs Q34 and Q44 helper names, mapping
  of tags to sheet projections and concrete entry and first-width
  consumer names. Retain the distinct final tests.
