# Running the 2,752-byte verification reference

[Reference.Cached.compute](../src/VerifierCached2752.lean) takes a fixed
HASH function and the public verifier input (message, public key and
signature bytes). It returns either `none` for an early rejection or the
computed public key. A computed key can differ from the supplied one.

```lean
import VerifierCached2752
open ShrincsGolf Alias29.U2752

def accepts (h : Hash) (input : ShrincsGolf.Input images2752.sizes .verify) : Bool :=
  Verifier.Reference.Cached.compute h input == some input.2.1
```

`Cached.compute_eq` proves equality with the
[original computation](../src/VerifierReference2752.lean) for every
HASH function and every input. `Cached.verify` carries that result to
the actual submission. Its output is `some ()` exactly when the computed
key matches and `none` otherwise. Every success uses 2,257 compression
blocks. The result does not assume the signature came from the signer.

## Which results are shared

1. [Wire.unpackDirect](Wire2752Direct.md) uses the two wire strips to
   read late marks and path siblings by index. The same profile bounds
   the high strip.
2. [Draw.decodeList](Uniform2752RankList.md) computes both halves of a
   row once. The coverage check and the chain loops use the stored digits.
3. [Cached.table](../src/VerifierCachedEnds.lean) saves the plain endpoints
   and then each of the nine absorbing endpoints in order. Reading an
   earlier endpoint for a later packet no longer repeats that chain.

The table proof starts with the original function on all indices.
Storing the plain values preserves it pointwise. Each subsequent insert
has the same effect as the corresponding update in `PairsEnd.append`.
Thus `Cached.packet_eq` identifies the entire leaf request before the
first leaf HASH. Tree traversal, path rejection and the final key
comparison are shared with the original reference.

These are evaluation choices in Lean. The linked RV64 program, charges
and signature format are unchanged.
