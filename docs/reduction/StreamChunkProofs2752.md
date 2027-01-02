# RS-27. Stream proofs without separate block declarations

In WarmCore.Intake.Light.Stream next to part, prove two generic lemmas.

```lean
theorem allChunk {p : Nat → Bool} {x y : List Nat}
    (a : x.all p = true) (b : y.all p = true) :
    (x ++ y).all p = true

theorem mapChunk {f : Nat → Nat} {x y z : List Nat}
    (a : x.map f = z.take x.length)
    (b : y.map f = z.drop x.length) :
    (x ++ y).map f = z
```

Use List.all_append followed by a and b for the first. For the second
use List.map_append, rewrite both premises, and apply List.take_append_drop.
There is no implicit length assumption. In particular, the last chunk
must match the entire remaining suffix.

In each stream stage retain the exact partition of List.range (s.q+1)
and its kernel equality check. Associate ++ to the right. Apply allChunk
or mapChunk once for every chunk except the last, discharging the first
premise by decide +kernel each time. Discharge the final residual goal
the same way. After chunks of total length m the right side of the
map obligation is the original list dropped by m, by List.drop_drop.
Thus the successive goals check the same inputs, at the same offsets,
as the old separate checks. The old extra check on the final length
is implicit in the last equality. Leave the cached grid, every value,
the public stage theorems and the Saved transition unchanged.

No arithmetic estimate or security allowance changes. The number
of arithmetic entries checked per decision is unchanged. Several
decisions now occur in one declaration, so aggregate kernel resource
use still requires a queued probe. Raw source reduction alone does
not establish retained bytes.
