# Usable reader copies carry a tag

RL-05 and R.13.3 D8 at bundle-0101e
`50533bfea70e0bd34a9303fcc344bff571add890`.
This discharges the `ConcreteDirectSpec.h_usable_tag` field using the
existing exact population counts. It takes the same
`ConcretePopulationSpec` as the direct record. It does not require
the installed charge families or a suffix event bound.

## Finite coverage lemma

Let (X) be a finite nonempty set of copies, (B) the finite tags,
(Y) the finite observations, (t : X → Option B), (o : X → Y).
Let (U : X → Prop) be usability. Suppose `¬ U x → t x = none`.
For each (b : B) let (w_b ≥ 0) and let (P_b) be a probability
law of total mass one on (Y). Write (N = |X|) and (λ) for the
unusable mass. Assume the exact two empirical equations

    |{x | ¬ U x}| = λ N
    castQ (|{x | t x = some b ∧ o x = y}| / N) = castQ w_b * P_b(y)

and (Σ_b w_b = 1 - λ). Put (A = {x | t x ≠ none}).
For each tagged point there is one pair ((b,y)) with
(t x = some b) and (o x = y), so the atom numerators partition
(A). Sum the second empirical equation over (y) and (b).
Nonnegativity makes `castQ` additive on these normalized counts.
The right side is (castQ (Σ_b w_b)) because every (P_b) sums to
one. Injectivity of `castQ` on nonnegative rationals then gives
(|A|/N = 1-λ). Since (N>0), (|A| = N-λN).
The first empirical equation gives (|U| = N-λN) as well.
The initial implication gives (A ⊆ U); equality of finite
cardinalities implies (A=U). Thus (t x = none → ¬U x).

The Lean finite lemma has this form in the reader-charge namespace.

```lean
theorem unusable_of_exact_tag_counts {X B Y : Type}
    [Fintype X] [Nonempty X] [Fintype B] [Fintype Y]
    (tag : X → Option B) (obs : X → Y) (Usable : X → Prop)
    (loss : ℚ) (w : B → ℚ) (law : B → ProbComp Y)
    (w0 : ∀ b, 0 ≤ w b) (total : (∑ b, w b) = 1 - loss)
    (dead : ∀ x, ¬ Usable x → tag x = none)
    (count : (Fintype.card {x // ¬ Usable x} : ℚ) = loss * Fintype.card X)
    (atoms : ∀ b y,
      castQ ((((univ.filter fun x => tag x = some b).filter
        fun x => obs x = y).card : ℚ) / Fintype.card X) =
      castQ (w b) * Pr[= y | law b]) :
    ∀ x, tag x = none → ¬ Usable x
```

## Installed instance

Use exactly `X := PairGrid (S.P.space (Q - 6))`,
with `tag := gridTag ... S.P S.tagRow` and
`obs := gridObs ... S.P S.obsHead`. Usability is
`fun i => S.B.usable i.1`. The unused halves have equal finite
multiplicity for every `ω`. Multiplying `S.count` by that
cardinality proves the first empirical equation. The denominator
in `ReaderSourceObservation2752.observation_count`,
`(Fintype.card (S.P.space (Q - 6)) : ℚ) * (2^128 * 2^128)`,
is exactly `Fintype.card X` by `Fintype.card_prod`.

For the atom count apply `observation_count` with `S.rowCount b₀`
and `S.hRows` at any fixed initial slot (b₀). Its law is
`atomLaw (Q - 2) (gameAt ... b) (optionsAt ... b)`. The two table
laws and the uniform tape all have total mass one. In particular
the opening salt in `RootEarlyExperiment.params` is uniform, and
`decodeLaw` is a map of the uniform answer into an option-valued
answer. An absent decoded answer is an output value and carries
mass. Summing output probabilities is the expectation of the
constant one, as in `ev_const` for these `ProbComp` laws.
The initial slot poses no empty-tag assumption: if `T.B` is
empty, (A) is empty and `tag_total` gives (lambda=1) directly.

Use `tag_total _ _ tg.rep_tags tg.hu tg.full` for the weight sum,
`S.idle_of_unusable` for the subset inclusion, and
`S.neSpace` for the positive grid denominator. The concrete result
is `ConcretePopulationSpec.unusable_of_idle` with the exact line

```lean
theorem unusable_of_idle (i : PairGrid (S.P.space (Q - 6))) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none →
      ¬ S.B.usable i.1
```

This removes the dependency on the separate hypothesis that
`tagRow_fresh` is nonempty on every live row. An atom-count upper
bound by itself is insufficient. A single usable copy may be
untagged while all observed tag counts are below an upper bound.
The equality in `observation_count` is used here.
