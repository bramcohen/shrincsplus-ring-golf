# What the 2,752-byte verifier accepts

For any fixed HASH function `h` and any verification input `input`, let
`r` be the evaluation of `images2752.run .verify input` under `h`.
[Reference.verify](../src/VerifierReference2752.lean) proves

* `r.output = some () ↔ compute h input = some input.2.1`
* `r.output = none ↔ compute h input ≠ some input.2.1`
* `r.output = some () → r.compressions = 2257`

Here `input.2.1` is the public key. No validity, key generation or
signing premise is required. A missing candidate rejects. A computed
candidate different from the key also rejects. The [resource bounds](VerifierBudget2752.md)
apply in every case. The theorem does not assert that spending 2,257
blocks implies acceptance.

## Computing the candidate

The reference uses only the public inputs and `h`. It needs no
instruction budget, machine state, memory invariant or execution trace.

1. [compute](../src/VerifierReference2752.lean) evaluates the digest,
   checks `good` and unpacks the signature using the selected profile.
   Failure of either test gives `none`.
2. [candidate](../src/VerifierReferenceLayers.lean) starts with the
   [ordered pair](../src/VerifierLoadedPath2752.lean) obtained from
   the guard, the 46 rows and the owner. It processes HT0 through HT3
   in order, using the same profile throughout.
3. [dispatch](../src/VerifierReferenceLayer.lean) draws from the
   incoming pair. [screen](../src/VerifierReferenceChildren.lean)
   checks the draw decoding, the reconstructed sibling's range and
   coverage of the decoded word. On success `children` takes the low
   128 bits of the computed leaf and the reconstructed sibling for
   the tree. Otherwise the reference stops with `none`.
4. The [tree computation](VerifierPathFull2752.md) checks each path.
   On the three lower layers it returns the ordered pair for the next
   draw. On HT3 it uses the token from the digest layout and returns
   the candidate key. An out-of-range path value stops the computation.

## Relating the reference to RV64

[Finishes](../src/VerifierReferenceExit.lean) records agreement for
all sufficiently large instruction budgets. `prepend` composes an
exact prefix with this result, adding its HASH blocks on success.
[dispatch_run and lower_run](../src/VerifierReferenceLayer.lean)
handle failed checks immediately and carry the actual node words
through each successful handoff. On a passing draw,
[Before.compose_blocks](../src/VerifierPassingBlocks.lean) gives the
completed leaf and the exact layer charge. The proof identifies its
two input nodes using the typed records and the digest address.
[After.exit_outcome](../src/VerifierTopExitExact.lean) handles the last
tree and public key comparison. [from_draw](../src/VerifierReferenceLayers.lean)
starts at PC 8188 using the first pair from the loader proof.

[finished](../src/VerifierReference2752.lean) adds the loader and
the two early failures. For a successful run it uses one profile's
prefix and suffix together, so the block sum is exact. The
[cutoff lemma](../src/VerifierReferenceExit.lean) splits a longer run
at the contest limit. The all-input cycle bound already rules out
an unfinished execution there, so the extra steps change nothing.
`Reference.execute` gives the two exits and x10 (zero for success,
one for failure) at that cutoff. `Reference.verify` transfers the
result to the [submission interface](Images2752.md).

This correspondence leaves a separate question for honest inputs.
One still has to prove that the keygen and signing images produce a
key and signature for which this computation returns that key.

[Reference.accepted_iff](SignerVerifier2752.md) also characterizes
acceptance using a unique typed record. The same argument reads the
output of a successful owner emission.
