# Compose the A5 launch with the actual Owner continuation

For any two stopped `Prefix` witnesses with the same image, hash,
cut predicate, initial state, and fuel, their endpoint states agree.
Evaluate both at continuation fuel zero and project the state.
`observe` at zero fuel returns its input state. This fact needs the
fuel and state equality and makes no assumption that the endpoint
predicates have unique inhabitants.

Use this equality at each successful lower handoff. The enhanced
report theorem supplies a timed raw trace to `z`, a `nextReady`
witness at the reveal state `v`, and the exact stopped suffix
`Prefix v z` of length `revealSteps l + advanceCost l`. Unpack
`nextReady` into `priorTo` and `handedStep` with endpoint `z'`.
The suffix carried by `handedStep` has the same predicate and length,
so `z' = z`. Construct the next `Entry` with this exact request,
by the same field projections as `entryOfIncoming`. In HT2 the
initial entry is already the launch request. In HT1 and HT0 the
preceding `handedStep` supplies the bank, frame, target, and the
required witness for the preceding request at exactly that state.

After HT0 the enhanced handoff reaches the ring. The Owner induction
returns a `Prefix` of length 359 from the same reveal state `v`
to its ring. This is the same length as the HT0 suffix with
predicate `ownerStop`. The equality above identifies the two rings.
Concatenate the permitted physical Owner trace with the three
permitted HT traces and the original post-reply trace. If the Owner
body misses, its frame supplies the ordinary last-level writer and
slot guard. If it selects, the ordinary packing route reaches the
successful halt instruction, which issues no queries at any fuel.

For a lower miss, use the matched physical report for the same
`Entry`. Its status is zero when the base model does not reach its
success PC. This follows from `AlignedAt`: the other branch carries
a `Selected` witness for that base model and hence reaches its
success PC. `lower_back` preserves the physical retry frame from
the actual request and report with its counts. Append
`Back.last_miss_steps` through the final-level reject guard. No later
row is run in this branch.

For a live final-level shared scan with the bank premise, the single
original scan query is therefore followed by a scan-free path to
rejection or successful halt. In the success case the suffix is
scan-free at all fuel: append raw execution at the halt, and use
monotonicity for budgets shorter than the timed path. In the miss
case use the rejection clock after the guard. The overlap lemma
excludes every candidate `r > c`, where `c` is the original cut, since
`c + 13 ≤ r + 12`. For `r = c` use `not_ready_succ`. This would
supply the unchanged-Ready exclusion for every canonical stage end
at the last level without requiring separately that the stage end
be the physical ring itself. The remaining unconditional premise is
the top bank at the originating canonical cut.
