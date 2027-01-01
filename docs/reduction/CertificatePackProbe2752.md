# Reduced certificate package probe

**Measured result for RT-01.** The pinned venue checker rejected the
tracked conditional root for size. The emitted tree was **54,094,981
bytes**, exceeding the 33,554,432-byte limit by **20,540,549 bytes**.
The checker reported 682 entries and only the total-size error. A
separate recursive filesystem count found 681 files and one directory.
The largest file was `ShrincsGolfCandidate/ReaderPack41E029.lean`,
2,095,740 bytes. Both the entry count and individual file sizes fit.

## Scope and reproduction

Use source revision `e14a14b9617168f9055f850be9b8a6d0be7b5c2f` of
`g6m42/cert-asm` and packer revision
`17953096b66545ace60eec520c5f2be8699db627` on main. Set
`SOURCE` to the source checkout, `OUTPUT` to an empty scratch directory
and `VENUE` to the shrincs.golf checkout at the repository pin
`1803805f94703c83f68110b5fda3eb326ce41557`. From the packer checkout run

```sh
python3 -IB tools/pack2752.py --mode s2 --src-dir "$SOURCE/src" \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --emit-venue --out-dir "$OUTPUT/venue" --summary-json "$OUTPUT/summary.json"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/venue"
```

The checker exited with status 1. The SHA-256 of `check_submission.py`
was `421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f`.
The same file at the rules pin in [PackageLimits2752](PackageLimits2752.md)
had identical bytes. The packer's reported tree SHA-256 was
`9dc0eaf4aa0f31ee3cb24aefcbf6da6ea29f713d140c7d34065dd1ea61812774`.

| Stage | Measured bytes | Measurement |
|---|---:|---|
| Raw local closure with vendored sources | 77,253,383 | tools/build.py --source-size Uniform2752CertificateReduced |
| Raw pack input | 77,223,196 | summary, raw |
| After declaration pruning | 66,986,445 | summary, R4 |
| After literal encoding | 64,709,047 | summary, R3 |
| After syntax compression | 56,641,935 | summary, R1 |
| Emitted submission | 54,094,981 | summary, R2 and venue checker |

## Limits of the measurement

The raw reports differ by seven vendored modules. The ten exclusions
in [the recovery note](CertificateTableRecovery2752.md) were absent.
The declaration pruner's `forward_imports` returns an empty list for
an unknown local module. For example, the staged PerWidth16 source
retained Days and dropped Quote16. A clean import scan of the packed
tree consequently cannot demonstrate that the original source closure
is complete. The supplied theorem also still takes premises. This
diagnostic does not establish a usable certificate or a size bound for
a completed proof.
