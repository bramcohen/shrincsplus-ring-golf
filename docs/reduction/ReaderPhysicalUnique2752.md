# A typed owner return cannot recur

The common packed endpoint from ReaderPhysicalCallback2752 does
not on its own imply equality of typed returns. The missing fact
is that each successful dispatch leaves the three possible resume
addresses forever. Those addresses are 0x7190, 0x7248, 0x7300.

Strengthen the dry execution used in SignLogA5Packed2752 with
the following invariant, with observe on image, h and ownerStop.

    ∀ k, 0 < k → k ≤ n → ¬ Typed (observe k s).1

For zero steps this is vacuous. For one ordinary step check the
destination PC. For a concatenation of lengths n and m, apply
the first bound for k ≤ n. Otherwise write k = (k-n)+n and
rewrite by the first Prefix at fuel k-n. Apply the second bound.
The three dispatch targets are resume+4, resume+12 and entry,
all outside the three-element set by cases on height. During
opening, lift_one places the next PC in the path or division
ranges, the pack strip, or reject. None contains a resume
address. During packing shift_one gives the strip or 0x74ac.
The three terminal steps go to 0x74b4, 0x74b8, 0x74bc. Thus
the strengthened invariant holds all the way to the endpoint.
After that, Prefix.finish fixes the endpoint for all further
fuel. It is not typed by the invariant at the positive packing
length.

Consequently for a fixed initial state and oracle, two prefixes
ending in typed states have the same length and state. If the
second length is larger, evaluating the first prefix with the
positive difference gives a later typed state, impossible.
Exchange the two for the opposite inequality. For equal lengths
evaluate both prefixes at zero extra fuel.

For two hashes and the same initial state require equality only
on requests made by both prefixes. Use replay_glue on the two
traces, then apply the one-hash lemma. In particular agreement
at cold slots is unnecessary. Compose with controlOfReturn to
obtain the following implication for two readings.

```lean
theorem Vectors.controlOfTraces
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image a.2.1 ownerStop s i n)
    (v : Prefix image b.2.1 ownerStop s j m)
    (tu : TracePrefix a.2.1 ownerStop s i n qs)
    (tv : TracePrefix b.2.1 ownerStop s j m rs)
    (eq : ∀ q ∈ qs, q ∈ rs → a.2.1 q = b.2.1 q)
    (left : a.2.2.Realized a.1 a.2.1)
    (right : b.2.2.Realized b.1 b.2.1) :
    Vectors.SameControl a b
```

The same-start premise is essential. A second key or a different
carry can change the initial state. In particular this result
does not turn an arbitrary existential choice into a local one.
