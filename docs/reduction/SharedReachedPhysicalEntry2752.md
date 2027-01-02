# Every reached stage has its physical row entry

Fix a live keyed shared cut, its selected stratum `s`, and the installed
termination bound. Use the scheduled clocks `e(n)` from the keyed prefix
and `sharedNext`. Suppose every stage before `n` passed, with `n ≤ s`.
Then at `e(n)` the execution is open below the cycle limit, satisfies
the physical `StageEnd` for `layerOfNat (s-n)`, and is outside both
successor cut predicates.

At `n = 0`, the padded shared-prefix witness gives exactly these three
facts at the prefix minimum. Installed termination gives the terminal
condition for that argument. At `n = k+1`, the previous `PassC` is
already evaluated at `e(n)`. It supplies openness and excludes the
successor cuts. Since `k < s`, the `sharedNext` part is the physical
`StageEnd` with layer number `s-k-1 = s-n` after converting the context
back to the keyed state and hash. This also rules out `FailC` at the
start of every reached stage without assuming a probabilistic price.

The physical continuation in each `StageEnd` is an HT1 request when
`s-n=2`, an HT0 request when `s-n=1`, and an Owner ring entry when
`s-n=0`. This follows by unfolding `Following` for the preceding HT
layer. Each witness retains the same actual entry, hash, state and
retained tables used by the scheduled computation. The result can be
used at the start of a physical tape proof with the scheduled clock,
without requiring the clock to equal a particular raw witness chosen
in the prefix comparison.
