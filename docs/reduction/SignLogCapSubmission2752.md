# Capped submission termination at 2,752

## Approach

Use the verifier's proved layer bounds for the actual verifier image.
Transport key generation through the unchanged code and layout. Keep
the signer's four segment obligations explicit.

## Estimate

The verifier takes at most 502,029 cycles. The reference key generation
budget allows 168,398,747 cycles. Both fit the machine limit. Only the
verifier's execution bound is unconditional here.

## Proof

Instantiate `Verifier.LayerBudget.limits_proved` with the key generation
and signing images of `SignerLog.sub`. For any plan with local key
generation paths, `SignerLog.key_local` transports those paths and
`Keygen.total_and_terminates` gives the strict cycle bound under the
budget fit. The fit follows from `Keygen.reference_bounds` for the
reference plan. Apply the three-program theorem. No moment or
footprint premise is needed for termination.
