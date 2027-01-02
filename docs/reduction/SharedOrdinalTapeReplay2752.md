# Replay a fresh labelled request tape under ordinal exchange

A conditional shared-row price uses an installed request tape together with
`ordinalCouple`. The latter knows only the ordinal request function and the
previous replies. Even an exact physical tape is insufficient until its
fresh, labelled projection provably follows that request function. The
following generic result links a proposed projection to the exchanged table.

Fix coordinate and site types `Q` and `I`, both with decidable equality,
a source table `z : Q → BitVec 256`, and a selector
`ask : ℕ → List (BitVec 256) → Option (Q × I)`. Introduce a prefix
predicate on lists of coordinate/site pairs with two constructors.

```lean
inductive RequestPrefix (ask : ℕ → List (BitVec 256) → Option (Q × I))
    (z : Q → BitVec 256) : List (Q × I) → Prop
  | nil : RequestPrefix ask z []
  | snoc {xs : List (Q × I)} {q : Q} {idx : I} :
      RequestPrefix ask z xs →
      ask xs.length (xs.map (fun x => z x.1)) = some (q,idx) →
      q ∉ xs.map Prod.fst →
      idx ∉ xs.map Prod.snd →
      RequestPrefix ask z (xs ++ [(q,idx)])
```

For a prefix `xs`, run `coupleRun ask xs.length (z,ω)` for any initial
auxiliary table `ω`. It is unstopped. Its history is
`xs.map (fun x => z x.1)`, and its two used lists are the reversed first
and second projections of `xs`.

Prove these facts by induction on the prefix witness. At a snoc step,
the old prefix length is the ordinal. By the induction hypothesis the
history supplied to `ask` is the given history. The two freshness
premises rule out the stop guard, since reversing a list preserves
membership. The old exchange table agrees with `z` at the newly used
coordinate by `coupleRun_unused`. Expand `coupleStep`. It thus appends
the required original answer and conses the two labels. Mapping an
append and reversing it give the three claimed list equations.

For any horizon `T ≥ xs.length`, every pair `(q,idx) ∈ xs` satisfies
`(ordinalCouple ask T (z,ω)).2 idx = z q` and its converse exchange
equality `(ordinalCouple ask T (z,ω)).1 q = ω idx`. Induct again on the
prefix. Old members use the induction hypothesis with the same horizon.
For the last pair the first induction supplies exactly the unstopped,
selector and freshness premises of `ordinalCouple_active_eq` at the
previous length, which is strictly below `T`.

Known, out-of-domain and repeated physical reads are not steps of this
prefix. In particular a selector that presents `(q,i₀), (q,i₁), (r,i₂)`
without filtering repeats stops on the second exchange, and the
third equality does not follow even when the two repeated replies agree.
The intended installed application replays these reads from fixed data
and previously learned answers while selecting a fresh labelled request.
It still requires the physical site and offer-index correspondence and
the proof that known or repeated reads are replayed this way. The prefix
lemma does not establish their costs or their conditional mass.
