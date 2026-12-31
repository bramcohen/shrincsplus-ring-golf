# Repeated machine word constants in boot

Use the following closed statement for each decimal literal in
{0,1,8,16,24,28,56,312,960}, replacing both occurrences and the suffix
with the same literal.

    theorem rvtn8 : (8 : BitVec 64).toNat = 8

By definitional reduction the left side is the residue modulo 2^64.
Each displayed constant lies below that modulus, so reflexivity suffices,
as in the original local proofs. Use the declaration at the same argument
position as each original show expression. Word is the 64-bit type there.
No simp attribute or new rewrite is needed. The shared declarations can
live at top level in the common machine prelude, charged here. Preserve
the existing import grouping. Verify visibility and matches in replay.

## Cost

Run python3 -I -B docs/reduction/scripts/BootWord2752.py on the frozen
SignerBypass2752 directory with residual.tsv. Output SHA256
486474a907b1f4a899316e0c893b17c8708fee94dda22701e484dfd80dbb12fc.
Keep only constants with five or more uses. Counts in increasing order
are 29, 13, 47, 36, 10, 11, 8, 5 and 5. Strip comments and spaces,
exclude all terminal and residual files, all bypasses and other proof
families listed in the script. No local binder, renamed label, CodeAt
site, scope or import is charged. Reserve 90 B per declaration including
its print and 200 B for placement. No credit for runtime or for additional
copies outside boot. Debit 22 to 24 B per dropped site if merged with a
future proof replacement.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.BW | 3 | astra-w17 | BootWord2752 share nine closed conversions across 164 occurrences | 0 | −2683 | 0 |
