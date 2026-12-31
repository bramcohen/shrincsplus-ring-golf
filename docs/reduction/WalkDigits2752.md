# Share the root digits between the two trace paths

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WS5 | matched source, pending integration | astra-w20 | TraceLight 5–65 and TraceLightBridge.state at 339386afd, recovered TraceRootRates line 37 compared by primary | 0 | −58000 | 0 credited |

Apply only against WalkHeaders 6.1 with LT where both modules
survive and the 63578 B excluded-file debit is present. No overlap
with sheet cuts. Primary compared all three recovered copies (SHA256 prefix
932b9a1c) on 31 December. All 58 clauses and the default
agree up to whitespace and the equivalent type names ℕ and
Nat. With WQ the four remaining excluded files still include
TraceRootRates. WS5 therefore reduces the WQ sensitivity from
1807503 B to 1749503 B before integration checks.

For modules prefixed Uniform2754ChainWarmProof, TraceChainLink uses
RootRates.digits at exactly the arguments of Light.digits in
TraceLight.digit. Both feed Flow.start. TraceLightBridge.state has
a reflexive zero branch. This suggests common data but does not
prove equality of the tables on arbitrary inputs.

TraceLight lines 5 through 65 inclusive cost 61122 UTF-8 bytes.
At 339386afd, extracting the 58 hex numerals there in source order
(load 0 through 28, false then true), formatting each as lowercase
hex without prefix or leading zeros except 0 itself and appending
LF to each gives SHA256
`9ca89761777ca870d4092355509a2c9adb9e126a27be8f507ca9560da2d69d94`.
The 434 occupied slots obtained by splitting each word into
560-bit limbs up to its leading nonzero limb are all distinct.
Deduplicating individual limbs within this table buys nothing.

Recover TraceRootRates. Compare every key and value as naturals
and both catchall branches directly. Abort this cut on mismatch.
If equal, extract the existing RootRates.digits into an import-free
leaf retaining its full namespace, type, equations and options.
Import the leaf from TraceRootRates and TraceLight. In Light use

```lean
def digits : Nat → Bool → Nat := RootRates.digits
```

with RootRates fully qualified from the root. Moving RootRates
unchanged preserves its equation lemmas. The new alias unfolds to
the same function, including outside the active domain. Restore
any needed Light equation lemmas within the 3122 B allowance for
imports, scope and adapters. Keep RootRates.paid, laneRead and
every numerical check, including all standard axiom reports.
The digest identifies data for comparison only. Queue both paths
and descendants together and measure kernel time and peak memory
before adopting, especially if reduction through the alias affects
the Light checks.
