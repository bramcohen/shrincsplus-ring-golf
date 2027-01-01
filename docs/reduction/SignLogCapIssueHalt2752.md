# S11 successful payment at 2,752 bytes

## Statement

Fix h, sk, m and the generated public key pk. Start SignerLog.sub at
z on (sk,m). In the returned top tree, take a reached paid scan with
n remaining draws after this draw and k remaining payments after this
payment. Use the actual selector, hash answer and route. Suppose no
retry cut for this payment is reachable and its continuation reaches
a successful HALT t. Put buf = readOutput sub.sizes sub.layout .sign t.
Then for some payload y,

* buf = wire.pack (nonce (baseOf z h) (2^25) n, y), and
* evaluating sub.run .verify (m,pk,buf) under h returns some ().

The pack places the 92 salt bits in the low positions of the 2,752
bytes. The no-cut condition excludes a later success after a retry.

## Approach and estimate

HALT alone gives the ECALL, mode and status. It says nothing about
the bytes. Two facts are needed. A machine trace from the paid visit
through the winning pack must give the bytes and live salt. Separately,
the emitted fields must recompute the generated public key in the
reference verifier. This second fact needs a mathematical relation
between the signed paths and the key. A trace confined to HALT cannot
prove it. The existing typed verifier reduces the check to one
candidate equality, but does not prove that equality.

The interface costs one wire projection and one verifier execution
conversion. The 180 fields stay symbolic. The main remaining work is
the path and key relation, including the chosen top pair, lower records
and owner result, and its preservation through the capped machine.

## Math for the interface

For the forward implication, project the salt of the packed bytes by
wire.stamped. Verification has the same execution on the two submissions
since the verifier image and loader coincide. Apply suffix_of_salt with
the initial message words. This supplies FinalOutput at each such halt.
Conversely, equality of the wire salt to the nonce suffices for the
pack equation using layout.rebuild and the payload of buf. For typed
fields, Wire.pack_salt gives the required salt value from field zero.
The result equivalence in VerifierTyped2752 then reduces verification
to candidate h digest fields pk = some pk.
