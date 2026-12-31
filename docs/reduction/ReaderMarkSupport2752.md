# Cancel marked products missing a coordinate

W19.35 replaces 269 of the 582 closed markValue comparisons in
the 81 Alias29MEval modules at 315d20a4c. The key is to inspect
each summand of the weight separately. A single unused coordinate
for the entire weight suffices in 180 cases. Another 89 need
different missing coordinates for different summands.

## Linear functional

In Alias29.FastRows the following is a transcription target.
Use four Booleans in order x,y,z,w. A true bit permits a
dependence, including dependence through an if condition.

```lean
abbrev W4 := ℕ → ℕ → ℕ → ℕ → ℕ

def usesOnly (i j k l : Bool) (F : W4) : Prop :=
  ∀ x y z w x' y' z' w',
    (i = true → x = x') → (j = true → y = y') →
    (k = true → z = z') → (l = true → w = w') →
    F x y z w = F x' y' z' w'

def markSum (b : ℕ) (F : W4) : ℤ :=
  let n := cap b+2
  total (fun x => total (fun y => total (fun z => total (fun w =>
    mulTerm (quickDiff b id x y z w) (F x y z w)) n) n) n) n

theorem markSum_zero (b : ℕ) (F : W4) (i j k l : Bool)
    (h : usesOnly i j k l F) (miss : (i && j && k && l) = false) :
    markSum b F = 0
```

Write N=cap b+2. First replace mulTerm d v by d times the
integer cast of v by cases on d=0. By induction on N, total is
the ordinary sum on range N. Also canon x f=f x by cases on x.
Thus quickDiff is the iterated difference in four distinct
coordinates with individual difference f(t)−f(t+1). These
operators commute by expanding two differences and rearranging
integer addition. For any one coordinate the undifferenced
amountAt b id vanishes at 0 and N independently of the other
coordinates. At zero the product in cnt vanishes. At N the
outer guard of amountAt applies. The other three difference
operators preserve both boundary zeros.

Choose a false bit by miss. Interchange the finite sums to put
that index inside, and commute its difference to the outside of
the other three differences. With the other arguments fixed,
usesOnly allows replacing the chosen argument of F by zero,
so F factors out of this inner sum. What remains is the
telescoping sum from t=0 through N−1, equal to the other three
differences at zero minus those at N. Both vanish. This proves
the theorem. Using id matters at the zero boundary. Do not
apply the same conclusion to an arbitrary transform of cnt.

## A small certificate without expanding powers

A mask is a subset of the four coordinates. For a finite family
S of masks use the invariant

    F is a finite pointwise sum of functions each using only
    some mask in S.

One Lean implementation is an inductive predicate closed under
zero, singleton introduction by usesOnly with mask membership,
and pointwise addition. Prove enlargement by induction. Addition
of represented functions takes the union of their mask families.
For multiplication take all pairwise mask unions. Induct on the
two derivations, distributing over sums and using the fact that
a product of two individual functions uses only the union of
their masks. Zero products give the empty sum. Power zero has
the singleton family containing the empty mask because the
constant one uses no coordinates. Induct on positive powers by
multiplication. This is important even for an identically zero
base. It is not necessary to construct the expanded sum in the
checker.

For each of the 44 markC, markA and markB specialized forms
introduce each cnt summand with precisely its variable arguments
and any guarded variable. The common n=cap b+1 depends only
on b. Prove usesOnly by substitution, retaining the guard
whether it is true or false. Forms equal to zero use the empty
family. These small lemmas can be shared across all b and v.
Propagate the families through the three powers k,a,c and their
product, using at most 16 possible masks. When the resulting
family omits the full mask, markSum vanishes by induction on the
representation, using markSum_zero on singletons and additivity
on sums. The result is definitionally the required markValue
equality after unfolding the product. A mask containing all
coordinates gives no conclusion. Keep its original comparison.

## Pilot and accounting

Run scripts/ReaderMarkSupport2752.py. It parses the specialized
forms and checks every comparison. The 269 exclusions match
exactly the zero literals at this revision. The ordered list of
excluded indices has SHA256
b1786347a2416960041318f3ec7aa722c51e40a4e33729c77d8785b09568e612.
All comparisons are excluded in 12 modules, some in 58 and none
in 11. The 313 residual comparisons retain their original checks.
Preserve all theorem names, conjunction order and axiom reports.

This removes 1729499 visits to the innermost summand on a direct
traversal, using (cap b+2)^4 per comparison. It is not an estimate
of kernel reductions after sharing. Allow +18000 B including
representation lemmas, specialized proofs and applications,
0 μG and zero CPU credit before a queued measurement. W21.46
addresses list bridges and does not by itself discharge these
closed comparisons. Reprice any changes to the same arithmetic
checks together. Risk is medium because keeping separate conjunct
proofs may reduce sharing of the remaining computations.
