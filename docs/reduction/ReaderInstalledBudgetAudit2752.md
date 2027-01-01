# R.13.5.2 installed row budget audit

**Verdict SOUND for the pointwise budget at `0f43ad445d`.**
The checked theorem is `LiveFees.installed_budget` in
`ReaderInstalledLiveFees2752`. It assumes `GD.Δ = B.layer`,
the installed layer agreement supplied by R.13.5.1.

On a usable draw, `installedFee` is the sum of the policy-row
fees chosen by `r6Row` over indices below `Q - 6`. A classified
step uses precisely the row of its `LiveKind`, because
`r6Row` matches on `r6Kind`. Each of the eight allowed kinds
has a verified charge below its row fee. On an unclassified
step the charge is zero and the default row fee is nonnegative.
Summing the step inequalities yields the five installed
terms with `liveStar` as the last count.

For the last term the actual `drawStars` uses `B.layer`.
The stipulated agreement makes it a Star on the classified
walk. Its request is `starQuery` at low byte 255. The Form
test uses a disjoint shape, so such a step cannot pass First,
the only test tried before Star. Consequently every counted
Star has classifier result `some .suffix`. Comparing the
step indicators gives `drawStars ≤ liveStar`. Multiplication
by nonnegative `floorQ` and the previous budget inequality
gives the advertised pointwise inequality. On an unusable
draw each term is zero. The proof also includes an empty
step range.

The concrete classifier only emits seed, suffix, middle, deep,
low and upperS. In particular it never emits guard or upperI,
even though those are allowed kinds in the generic theorem.
Its precedence determines which of several tests is counted.
The pointwise charge comparison uses those actual assigned
kinds and therefore needs no converse saying that every
physical hit is classified under its own kind. The separate
hit estimates for eD, eM and eA still require their explicit
fiber data from R.13.6.2. In the suffix assembly
`installed_budget` bounds charges by `installedFee`;
`h_suffix_fee` must independently bound that assigned fee
by the service charge on the same tag and row.

The exact declaration has a `#print axioms` command.
No VM or axiom report was obtained in this audit.
