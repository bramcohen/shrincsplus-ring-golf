# Labelled bucket updates

Represent a bucket by the machine link chain together with a list of
128-bit labels in the same order. Equal pairs of memory words imply equal
labels by applying the four-limb packing injection to two repeated pairs.
Thus freshness and a length below 256 imply the append routine's Accept
test. A successful append adds the new label at the end.

A nonempty scan executes in at most 13 steps. It returns the first partner
and writes a cursor. Provided the cursor is separate from record words and
remaining links, those writes preserve both the returned label and the
labelled suffix. This is a statement about the post-write machine state.

The check models separate head, cursor and record slots and exercises
empty through full buckets. The Lean hypotheses still require freshness,
occupancy and separation for the caller's actual layout.
