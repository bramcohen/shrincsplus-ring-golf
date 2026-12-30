# HT3 launch on the capped signer

## Approach

Check each shared instruction and the entire data block. Replay the
legacy signer from the synthetic loaded state, comparing every fetch
from entry at 0x5808 to the seek at 0x5a3c after the first post-builder
hash. This covers the root in [0x5808, 0x5e04) and builder in
[0x5e04, 0x621c). Transport code windows and finite execution prefixes
under this range condition.

## Estimate and replay

Run `python3 -I -B docs/reduction/scripts/SignLogHT3Clear2752.py`.
Of the 7,964 shared words, 134 change in the capped image and 54 in
the earlier log image. The script checks the image digest and exact
change list for the available version. Neither list touches the
645-word region. The extra 42 words are beyond it. The data at
0xff6000 is the same 40,960-byte list by construction. The synthetic
replay takes 31,217,558 instructions with 380,724 one-block calls.
It visits 502 distinct PCs and reads no data from the image payload.
At each step the next state depends only on the current instruction,
current state and the fixed reply function. The per-fetch comparison
therefore certifies the same replay on the capped image.

## Proof

An index in [4610, 5255) is outside the changed list by
`SignerLog.clear_tree` applied to the aligned address 4096 + 4i.
Use this fact for all words of a code window. At a single state
`SignerLog.fetch_eq` also covers an unaligned PC. This gives the same
ordinary steps under an invariant contained in the region.

For hash calls as well as ordinary steps, unfold the interpreter at
fuel one. It depends only on the fetch because its recursive call has
fuel zero. Split a run of length n+1 at n. If the results at n
agree and the legacy PC there lies in the region, the one-step
resumptions agree. Induction gives equality at every cut up to k.
At k the legacy run equation with zero residual fuel specifies the
endpoint and charges. Splitting the new interpreter at k now gives
the same prefix charges with any remaining fuel and the new interpreter
continuing from that endpoint. No condition on the PC at k is needed.

The replay supplies an example of containment. Transport for an
arbitrary hash function still requires containment for that execution.
