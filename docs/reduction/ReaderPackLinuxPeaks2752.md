# Provenance of the Linux memory observations

W21.212 update. Compare the successful M40000 files from the Linux
rerun of P-20261231T052542-primary-untimed40b with the inputs to
int3m and int3n. The archived GNU time logs report KiB. Convert by
multiplying by 1024. Require exit status zero, the manifest SHA256
on the saved source and the manifest trace in the receipt. All 19
saved log, source and receipt triples pass these checks. Eight have
process peaks above 16 GiB.

| Module | Peak bytes | Source difference from int3m/n |
|---|---:|---|
| Uniform2754PairedHighStep9 | 40776929280 | Run import instead of Gen, plus probe comment |
| Uniform2754PairedHighStepU64 | 28045475840 | Run import instead of Gen, plus probe comment |
| Alias29Check28B | 25059438592 | Identical bytes |
| Alias29Check28C | 22279733248 | Trailing probe comment |
| Alias29Check28D | 17837064192 | Trailing probe comment |
| Alias29Check28E | 17609244672 | Trailing probe comment |
| Alias29Check10B | 17818062848 | Identical bytes |
| Alias29Check15B | 17504382976 | Identical bytes |

All eight manifest traces differ between the Linux trial and int3m/n.
The HighStep proof text is unchanged below the import and above the
probe comment. The import difference means the Linux peak for that
module describes a different development tree. For the three entries
with byte-identical source, the distinct trace still limits the
comparison. Keep these eight numbers as historical stress evidence
alongside the source-matched Pack41 forecast. They measure the full
Lean process with kernel checking. Comparator replay peaks remain
unmeasured. W21.212 retains its existing charge.
