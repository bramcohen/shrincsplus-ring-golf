# HT3 frame agreement by intervals

Keep the existing private declaration in HT3.Frames.

```lean
private theorem agree : ∀ j : Fin 824,
    schedule j.val = (modulus j.val, capacity j.val)
```

For j below 412, modulus is the first field of Top.row and capacity
is its target except at j below two, where it is zero. The schedule
and Top.row compare against the same ordered cutoffs 2, 4, 8, 16,
32, 64, 103, 128, 206 and 256. Split simultaneously at each cutoff.
Each true arm identifies the pair by reduction. In particular the root
pair is (524288, 0) because the root has no output list. The
remaining arm below 412 gives (1, 13).

For j at least 412 all ten tests are false by transitivity. The
schedule's upper test j < 824 follows from the index type. Both
descriptions then give (0, 5). The index bound is essential, since
at 824 the schedule returns (0, 0) while the pair remains (0, 5).

This is the same interval argument used for the retained top rows,
specialized to the two fields written by frame setup. No instruction
slice, layout or downstream statement changes.

In Lean the first comparison handles the exceptional root. For the
other nine tests, a single lemma projects a conditional row to the pair
of its modulus and target. Each application leaves the false branch.
In the standalone model the finite check took 735 ms of type checking
and 588 MB peak sampled memory. The projection proof took 2.69 ms of
type checking, 53.3 ms elaboration and 426 MB peak sampled memory.
