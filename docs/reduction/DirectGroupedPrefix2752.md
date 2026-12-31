# Direct grouped replay through load 23

Use the integer comparison at the end of
[DirectGroupedTransfer](DirectGroupedTransfer2752.md), with
the same source hypotheses. For each completed load q=3..23 let
N be the unrounded numerator returned by evaluate and let z be
the installed pairTicks entry at q−1. The following test uses
the source implementation of the replay and the independent list
of Lean targets at this branch's base 9b5586cc3.

    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeGroupedPair2752.py --counts > grouped.out
    python3 -I -B docs/reduction/scripts/DirectGroupedLimits2752.py grouped.out 23

The second command uses the first 21 flushed rows, also valid
while the first command continues. It checks their load indices,
the reported ceilings, and by integer arithmetic

    (z−1)·2^512 < 10^6·N,   N ≤ floor(z·2^512/10^6).

All 21 pass. The latter inequality gives the required directLimit
comparison after multiplying by the positive directDen and applying
the transfer. The smallest integer slack is at load 22 and positive.
The installed sum through 23 is 752505231 millionths of one μG,
including the two initial zeros.

SHA-256 of the 21 original lines with LF is
`b842b035058be4a22072f68d9f830865d0cc07b26be0ac039aeda9ae04ac4e91`.
SHA-256 of the second command's output is
`a695bf446f45dc395a42741a8bd03efadadd0698e17db5a79916cd6faf6f1319`.

This reports a paper argument with an integer replay, independent
of the optional open-rank estimates. It does not establish kernel
validation, the resource limits, or loads 24..28.
