# Eliminate one power variable at a time in Alias29Eval

W19.39 is an alternative to W19.38 on the same 396 unmarked
queries at 315d20a4c. Use its code_eq reduction and signed
difference table. The new idea is to share partial power sums
between queries whose exponents have the same prefix. This
avoids forming the product of all three powers at every point.
It uses the actual large radix throughout and takes no source
credit for generating candidate literals.

## One elimination

The following transcription target is a version of project_sum
that absorbs one power into the coefficient of the remaining
coordinates.

```lean
theorem moment_step {ι κ : Type} [DecidableEq κ]
    (S : Finset ι) (tailKey : ι → κ) (x : ι → ℕ)
    (d : ι → ℤ) (e : ℕ) (rest : κ → ℤ) :
    (∑ i ∈ S, d i * (x i : ℤ)^e * rest (tailKey i)) =
    ∑ t ∈ S.image tailKey,
      (∑ i ∈ S, if tailKey i = t then d i * (x i : ℤ)^e else 0)
        * rest t
```

Apply project_sum in ReaderEvalProjection2752 with coefficient
function i ↦ d i · x(i)^e. This does not require an injective
tailKey or distinct values of x. The equality is simultaneous
in rest, so a single proof serves all continuations.

## Invariant

Fix b,s,m and an ordering of the three forms. Start by summing
the signed increments d at identical triples. After j eliminations
a record indexed by a requested exponent prefix E and remaining
tuple T contains exactly

    ∑ d(i) ∏_{l<j} X_l(i)^E_l

over original points i with remaining tuple T. Missing records
denote zero. This holds initially by grouping. For the next
exponent e, multiply the record by the e-th power of its first
remaining coordinate and group by the tail. On each old fiber
this coordinate is constant, so moment_step proves the invariant
at j+1. After three steps the tuple is empty and each record is
the corresponding signed answer. Permute exponents with coordinates
so commutativity identifies this product with the original one.

At each record start with its coefficient h. Emit h for exponent
zero if needed, then multiply by the first remaining coordinate
once per exponent through the maximum requested at that prefix.
Induction on e gives h x^e even if some intermediate exponents
are not requested. For x=0 stop after exponent zero. For h=0
skip the record. Only omit a prefix when no requested tuple
extends it. All these rules preserve the invariant, including
zero powers at zero bases.

Use the order central, front, back except at (b,s)=(1,2) or
(1,3), where front goes first, then central, then back. At
(b,s,m)=(0,4,2) use front, back, central. These choices move
identically zero exponents to the beginning so that the first
merges cost no multiplications. No optimality claim is needed.

## Pilot, boundaries and price

Run scripts/ReaderEvalMoments2752.py with the S sizes.tsv
manifest specified in ReaderEvalProjection2752. The pilot
shares the source parser and grid construction with that
script. It checks the full results against both Eval and
CachedRows twice. In the first run it groups by (b,s,m).
In the second it also separates each source module. All
396 values agree in both runs. The first run's ordered output
SHA256 is 20423563a300ae86e78fdb6d2e60daba4752e7d79ca03dcbd5149b06b450fbe1.

| Sharing boundary | Groups | Multiplications by a form |
|---|---:|---:|
| Existing Eval modules | 61 | 736097 |
| All queries at one b,s,m | 11 | 320651 |

The counts include intermediate exponents and exclude setup,
sorting, additions and key comparisons. They are single
multiplications on signed partial sums, so the 993020 complete
three-power products of W19.38 are a different unit. Prefer a
per-module pilot before attempting the larger groups. Each
elimination can use a checked permutation and adjacent merges
as in W19.38. Require all individual output equalities and
diagnostics and retain the original module interfaces. Budget
+31000 B total including shared signed-table and grouping
proofs, 0 μG and zero CPU credit pending a queued pilot. Risk
is high due to the intermediate tables and proof sharing.
Do not add W19.38's price to this one. W21.51 candidate
generation is separate from checking.
