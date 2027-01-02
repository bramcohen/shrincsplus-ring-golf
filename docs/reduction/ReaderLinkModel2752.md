# A smaller setup dependency for the full-session bound

The compiler only uses the public output of key generation. Replace
the executable keygen trace in the full-session setup by the following
program. After the same finite list of signer invocations, compute the
top and the two intermediate words as in ReaderLinkRootFrame. Read
repeat one at the second intermediate word, then return the same
triple of pair and two words. No comparison of keygen query lists is
required. The prefix-only construction is unchanged.

For any hash H write (p,A,B) for the result. By actualDefaultPacket
with both hashes H and the defaulted top pair, the actual public key
is pkRootOf p (H (repeatQ 1 B)). This holds even on top failure.
The complete setup footprint is now exactly the signer union, the
top query list, and merge p, repeatQ 0 A, repeatQ 1 B. Use
queryList_bind and the singleton list of each hQuery. The setup
record preserves its returned triple. It also preserves the answer
at the last address, by the same mask argument used for a signer
query. Thus it preserves the actual public key, and still preserves
every signer response. This is a functional refinement for all
tables. It neither assumes nor proves any trace equivalence between
the model and executable key generation.

At a usable point, paid_info identifies all three canonical
addresses. Distinct classifier cases force an observed query equal
to a canonical address to be at its own stage. Repeat the argument
of ReaderLinkPartition with the new exact footprint. The residual
noncanonical internal witness is now a member of the top list or an
actual signer list, with no additional keygen alternative. Since the
setup changed, apply the original grid bound afresh on this setup.
No union bound over the old and new events is used.
