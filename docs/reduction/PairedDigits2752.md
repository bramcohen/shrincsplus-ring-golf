# Paired start lists and packed fields

## Approach

Preserve the match keys, scalar prices and all kernel checks. Use one
radix-90 list decoder for the starting values and for chunks of the packed
boundary and mass constants. Evaluate the decoder before kernel checking.

## Estimate

At f11fda2005, file lengths for the seven modules total 174,684 bytes.
A source scan measured 121 nonempty match lists (3,192 entries) and eight
large hexadecimal literals. Testing chunk widths on the literals gave
10,114 encoded characters at 208 bits for the three boundaries and 3,127
at 72 bits for the five masses. The decimal lists require 51,569 payload
characters by counting digits and one length tag per element. Estimated
net saving is 75 KB raw before the venue packer. Some hexadecimal size
savings overlap the packer's base-85 pass.

## Worked argument

Write the count of significant radix-90 digits as one character and then
write the digits most significant first. Zero has length zero. Every tag
is below 90 because all words here are at most 208 bits and 90^33 exceeds
2^208. Each input character lies in the same 90-character ASCII alphabet
in the encoder and decoder. The decoder consumes at least one byte for
each element, so the string length bounds the number of steps. Horner's
rule recovers the word. Reversing the accumulator restores the list order.

For an integer split into little-endian w-bit chunks, the high suffix
represents the quotient by 2^w and the first chunk the remainder.
Right-folding with a left shift by w and adding the current chunk
reconstructs the integer, including internal zero chunks. The width is
only a storage choice. The original 416-bit mass extraction remains intact.

## Replay

Run `python3 tools/replay_notes.py paired_digits` to execute
`docs/reduction/scripts/paired_digits.py`. The replay recovers and hashes
the original files in FILES order, then checks exact re-encoding.
Measured output

```
57d18cf84858bb9513c74597513de15d1d254936534c97d1a70b249f818b0e8e
129 literals, 174684 -> 91769 bytes excluding decoder
```

The decoder measures 918 bytes by file length, giving a measured net
saving of 81,997 raw bytes. The script's `--lean` option emits literal
equality probes against the recovered list and integer constants.

The decoder passed tools/build.py. Pinned Lean verified all 129 emitted
examples by reflexivity. The recovered sources also matched git show at
f11fda2005 byte for byte. Applying the 17953096b6 Base85PackR3 pass to the
affected files measured 155,825 bytes before and 92,687 after, including
the decoder, for 63,138 bytes saved. This measurement excludes subsequent
renaming and bundling. The import scan measured 1,904 modules and no
unresolved or excluded imports. Full downstream elaboration remains open.
