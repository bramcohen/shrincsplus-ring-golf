# All HT3 launch fetches lie in the shared interval

## Approach

The builder containment proof uses its internal calls. For the rest
of the launch, the existing caller and first-tip proofs accept arbitrary
images with the required code windows. Instantiate them on an auxiliary
image that decodes no instruction outside [0x5808,0x621c).
The auxiliary image is a proof device only. The two signer images
are unchanged.

## Estimate

The 645 words between indices 4610 and 5255 include all required
windows. The replay in `SignLogHT3Clear2752` observes 502 distinct
instruction addresses. The script `scripts/SignLogHT3Bounds2752.py`
compares every address in the auxiliary image to the corresponding
legacy instruction or the rejected SYSTEM encoding used as padding.

## Proof

Below the start, pad with 0x00001073. Its opcode is SYSTEM but it
is neither ECALL nor EBREAK. Above the interval the list has ended.
In the interval the word indices and decoding agree with the legacy
signer. An unfinished run of length k on this auxiliary image must
fetch an instruction at every prefix of length n less than k.
Otherwise the run at n+1 would fail, and stability with extra fuel
would contradict the unfinished exit.

Split at the last step. Induction transfers the exact interpreter
result at each strict prefix and at k to the legacy signer. At k
the caller can use arbitrary remaining fuel by splitting again.
Apply this argument to the four caller steps and to the path from
the builder return through the first seek. Join these two segments
with the existing builder result. The resulting legacy launch
carries a bound on every strict prefix. This also gives transport
to the capped signer at the same state and price.
