# Packing rank cache and price entries

## Approach

Keep the RS-14 verification tree and query fallback. Generate one string
per cache or price table. Expand the strings to the same natural numbers
during elaboration, before the existing kernel reductions.

## Estimate

Measured on 7a03663e22 by scanning the six hexadecimal lookup literals,
there are 4,251 fields of 32 digits each, or 136,032 hexadecimal characters.
An encoding pass over those fields measured 40,205 radix-90 characters.
Estimated net raw reduction is 94 KB allowing for a shared decoder. The
S2 base-85 pass already shortens the original literals, so the estimated
packed saving is about 43 KB. The D1 bundle must reproduce each standalone
file and its own manifest before delivery.

## Worked argument

Read the original natural number from its least significant field first.
The generator sorts by 32-bit key and then 96-bit value. Starting with
previous key zero, store each key increment and value in little-endian
radix 90 with no leading zeros. Zero occupies no digits. Since 90^5 exceeds
2^32 and 90^15 exceeds 2^96, the maximum digit counts are five and fifteen
respectively for arbitrary fields. The measured maximum value width here
is 84 bits, so the value count is at most thirteen. The checked encoder
requires the combined tag to fit one character. For lengths a and b the
tag is a + 6b, with a at most five. Division and remainder by six therefore
recover both lengths uniquely.

After j records, the accumulated key equals the jth original key by
telescoping. Place the reconstructed field at bit offset 128j, starting
with j equal to zero. Since the low value has at most 96 bits and the
key at most 32, the field cannot overlap its neighbors. Each record consumes
a tag, so the byte length bounds the number of decoder iterations. Existing
verify checks still establish every cached value, independently of the
encoding. The cache-miss branch is unchanged.

## Measurements

Measured by UTF-8 file lengths over RankCache and the six generated tables
against 7a03663e22, source size drops from 186,732 to 92,054 bytes, saving
94,678 bytes. Applying the pinned 17953096b6 Base85PackR3.pack_hex_literals
to each file gives 135,917 and 92,054 bytes, saving 43,863 bytes at R3.
This is a local pass measurement. Whole-package size remains open.

An isolated pinned Lean test compared all six expanded numbers with the
original hexadecimal constants extracted by git show, by reflexivity.
Regeneration via tools/d1_bundle.py verified the six generated source
digests and changed four staged output digests. Repeat with a fresh output
directory and compare sorted SHA-256 lines in its src directory with
docs/d1_bundle.sha256. Full dependent proof elaboration remains open.

The upstream run table at fd9c27ff7 uses a separate radix-64 stream.
Its 89-character alphabet excludes comma, hyphen and backslash from
ASCII 35 through 126. Values 0 through 63 encode literal digits. Values
64 through 88 encode runs of 2 through 26 zeros. The generator splits
longer runs at 26 and uses a literal for a final single zero. Measured
by running the three D1 generators in comparison mode, the run source
and all six cache and price sources match.
