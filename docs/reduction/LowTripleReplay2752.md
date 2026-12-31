# Low child table replay

The 12 part modules on 7eb47ddebe0ef098ff0499388ae765d7e6012c25 match
the input blobs in the frozen ledger. Both audited replays keep all 125
theorem declarations. The three root files keep their imports, child
references, bills and fee proofs.

| Part suffix | Linear node numbers |
|---|---|
| 0P1, 0P2, 0P3 | 4–6, 7, 8 |
| 1P1, 1P2, 1P3 | 4–7, 8, 9 |
| 1P4, 1P5, 1P6 | 11–14, 15, 16 |
| 2P1, 2P2, 2P3 | 3–6, 7, 8 |

## Exact transport

The lists in a linear node are ordered. For a `Line` the fields are
`intercept, slope, scale`. For a `Row` they are `last, amount, ix`.
Restoring all three fields at each position and the length determines
the list by induction on its constructors. In particular repeated rows
and line indices must remain in their original positions. Replacing the
list by its reconstruction preserves a linear certificate with the same
children. Induct up the tree from the unchanged tips and classic nodes.
Both children may name the same node, in which case the same equality
applies twice. Shape only reads the shape fields.

For example, in `Uniform2752.ChildRepair.Low2752T2` the last part keeps
the following exact obligations with the original proofs.

```lean
theorem ok8 : c8.check zn 2 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 2 := ⟨ok8, ln8, rw8, all7, all7⟩
theorem shape_eq : Uniform2752.Trees.ht2 = .join 90 10988 1328199 c8.shape c8.shape := rfl
```

Preserve both `childL` and `childR` applications of `Cert.sound` to
`c8` and `all8`. At every other node keep the existing weight and
children in all corresponding obligations. The Boolean checks certify
validity. Exact identity to a historical source also requires comparing
the reconstructed values with that source.

## Replays

* W23.LC at 2ca6c797ac, ResidualMix2752. Each list resets all three
  previous values to zero. Base85 undoes each four-byte block. For each
  field, accumulate seven-bit digits with multipliers 1, 128, … until
  the high bit clears. Even values add half, odd values subtract half
  the successor. The previous triple and cursor are thus restored after
  each complete triple. Stop at the count before the zero padding.
  The 46 lists round-trip 58,937 triples into 670,580 payload bytes.
  SHA256 of payloads joined by one LF in ledger and declaration order
  is `746e43bf6544e5677b661543038e323c5aac53004bfd9a94b0e7e8cf5389b1e6`.
* W23.LR at 983a075354, LowRuns2752. A run with index k and length u
  starting after p emits T from p+1 to p+u. With S equal to 2^64,
  D equal to scale times S and N equal to intercept times S plus
  slope times m times (T times S plus h), emit (T, (N+D−1)/D, k)
  using natural division. The next run starts after p+u. Each scale
  is positive. Thus (N+D−1)/D is the least natural amount x satisfying
  N ≤ xD. The replay additionally compared ordered triples for equality
  at every index, including line changes. All 58,287 rows match for 650
  lines. Count lists occupy 2,509 bytes in the audited representation.

These checks update the existing option rows. Queue cost and packaged
size remain unmeasured.

## LR pilot

Run `python3 -I -B docs/reduction/scripts/LowTripleReplay2752.py 2P1 2P3`
from the repository root. SHA256 of stdout is
`51d528f4e3df5f9d6067c4c64830790345b771f41d23b3dee4fcbf8dd0cd024c`. Add `--write` to
regenerate the two sources. The minimum endpoint is 135 and the maximum
is 10,988. The shared executable function traverses lines and counts.
The old list of lines and the evaluator read the same input. Only the
row list is quoted. The certificate checks remain on its quoted result.

## Full LR replay

Omit part suffixes to check all twelve parts. The SHA256 of stdout is
`68d2eaa66c1893cbcb6926642f8f948db9036ba4055a910fdf87e52a769589f4`.
The output records each generated source hash. The generator checks every
row against the original before writing any replacement for that part.

| ID | Stage | Owner | Evidence | μG | Raw source bytes | Seconds |
|---|---|---|---|---|---:|---|
| W23.LR | 2 | astra-w17 implementation | 12 parts, 23 linear certificates, digest above | 0 projected | 2270674 → 83934 | unmeasured |

The new byte count includes the 886-byte shared Lean module and all
125 axiom reports. The lakefile adds one module. Comparing the sources
shows identical certificate declarations and proofs, including all 81
`by decide +kernel` bodies. All three root modules are untouched.
Packaged cost and successful Lean validation require separate evidence.
