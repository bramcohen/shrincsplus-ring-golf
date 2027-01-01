# R.13.4.2 accepted-mask implication audit

**Verdict SOUND for the conditional supplier at `0f43ad445d`.**
The exact root is
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.MaskAccepted.maskExcludes_of_stageFailure`.
Its input is the same stage failure and address test as
`OpeningWinner.MaskExcludes), with the conclusion
`¬ accepted v` at each matching address.

`MaskExcludes` asks for `decide (held accepted v) = false`.
The inner `held` is defined by `decide (accepted v)`.
Assuming the inner Boolean holds gives `accepted v), which
contradicts the given stage-failure exclusion. The two Boolean
layers therefore preserve precisely the stated proposition.

The census variant explicitly handles the four address projections.
At owner failure the address is the full place; at first, second
and third it is the successive tail. The corresponding equality
from `addrEq` transports membership of the failed place's
coordinate to the candidate excluded place. That membership is a
disjunct forbidden by `Census.keep`. The order of the disjuncts
matches the four cases of `inFailureSet`.

The supporting `place_eq_picked` uses `Paid.scan.live` to bound
the salt index and identifies its actual hash answer with the
split-salt query of the issued signature. With the matching
roots, `selectPhys_some` gives the resulting picked place.
At point2752, `read_pick` at h = 197 and T = 75723 equates
that place with `Trial.place`. The same query and point
calculation underlies `hlive_of_kept`; it turns kept at the winning
place into held at the picked place. These checks use the explicit
salt, key, hash, message and root agreements in their signatures.

The installed consumer's `h_excl` still needs actual
`hstage`, or the concrete `hzero` mapping each paid failure to
the appropriate census failure set and an equality of accepted
predicates. Neither local place lemma gives this mapping.
`h_act_sub` is a separate implication from menu activity to
tag acceptance and is still passed in independently. The local
reduction therefore leaves the concrete R.13.2.2 and R.14.2
dependencies in place. The module header also mentions
`paidSplit_maskExcludes_and_live`, but the named declaration at
this revision is `maskExcludes_of_stageFailure`.

No VM or axiom result was obtained during this audit.
