# CERT.4, CERT.5 and CERT.6 verifier limits source audit

**SOUND** as the three stated certificate fields at
`392d49252324b179ae3e5e49eb9ccc72cdf3564f`.
The common theorem is `Alias29.U2752.Verifier.LayerBudget.limits_proved`
in `VerifierLimits2752`. Instantiate its two image arguments with
`Keygen.Image2752.image` and `SignerLog.image`. The submission it
constructs is the definition of `Alias29.U2752.images2752` at that
revision. The first, second and third conjuncts supply CERT.4, CERT.5
and CERT.6 respectively. The fourth conjunct gives the verifier arm
of termination. The recorded empty premise lists are correct.

The theorem applies `limits` to `remaining_proved` at the same
image parameters. The latter applies `layer` at an arbitrary parsed
input and arbitrary oracle. In `close`, the loader handles rejection
before a layer is entered. In the parsed case the four layer segments
are bound in order to the loader's segment and terminal continuation.
The closed segment has allowance 2,257 compressions and 208,619
ordinary cycles. `fixed_candidate_limits` then applies at the
submission's concrete size to supply the universal evaluated bounds.
No honest-input or successful-verification restriction is present.

Direct arithmetic on the source constants gives the cycle bound
208,619 + 130 × 2,257 = 502,029 and the signature allowance
2,752 × 200 = 550,400. The compression inequality cross-multiplies
to 5,024 × 2,257 = 11,339,168 ≤ 11,340,992 = 4,121 × 2,752.
These are exact counts and allowances from the source, not timings.

Source audit only. No VM job or axiom result verified here.
Certified value and Lean source deltas are zero.
