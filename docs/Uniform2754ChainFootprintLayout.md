# Packed End.Layout streams

[The emitter](Uniform2754ChainFootprintLayout.py) generates six replacement
modules under the original `Uniform2754ChainCompactRows0` through `Rows5`
names and one [shared elaborator](Uniform2754ChainFootprintLayout.lean).
Each branch retains its original key, descriptor and `End.expand` depth.
Only its stream literal changes syntax. The output term is one raw `Nat`.
The original `blob` and `matrix` definitions and their callers keep the
same interfaces.

## Layout

The first 13 characters give byte widths for the columns, checked against
the original 14 offsets. Each triangular page has at most 45 cells. Encode
them in descending order of position so decoding can append one cell at
a time by shifting the accumulated stream.

Each cell starts with a two-digit base-88 mask of nonzero fields. Zero
needs no payload. For a singleton the next scalar is the entire field.
Otherwise it is a common factor, followed by one positive quotient per set
bit, low column first. The encoder uses the greatest common divisor.
A scalar header `26*t+w` gives its number of base-88 digits `w` and
a shift of `4*t` bits, where `t` is 0, 1 or 2. The encoding uses the
same alphabet as [StorePack](Uniform2754ChainStorePack.md).

The emitter decodes every packet and checks the cell count, descriptor
and stream before reversing the substitutions. This reproduces the six
original sources byte for byte with LF endings. Lean checks the resulting
integers directly against all original hexadecimal literals by `rfl`.

## Replay

Use the project Lean environment from trade2755. Each output directory
must be new or empty. The audit needs Lean alone. Production also uses
`Uniform2754ChainCompactEndLayout` and `Uniform2754ChainCompactEndGrid`.

```sh
python3 -B Uniform2754ChainFootprintLayout.py --out /tmp/layout-audit --audit --check
python3 -B Uniform2754ChainFootprintLayout.py --out /tmp/layout-prod --check
```

Omit `--check` to emit only, or use `--index 5` for the largest shape.
The six tables contain 358 pages and 8,941 cells. Their source shrinks
from 2,423,672 to 868,002 bytes including the decoder, saving 1,555,670 bytes.
The outer Rows module stays unchanged.

[Verification records](Uniform2754ChainFootprintLayoutMetrics.jsonl)
cover the helper and six independent comparisons on Lean 4.33.1 on Linux.
All 358 streams matched in 38.4647 seconds, peak RSS 802,394,112 bytes.
These checks establish equality of the stream literals. Replay of the
production modules and downstream price proofs is separate.
