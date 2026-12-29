# RV64 verifier for 2,752-byte signatures

[VerifierImage2752.lean](../src/VerifierImage2752.lean) defines
`Alias29.U2752.Verifier.image : ShrincsGolf.Riscv.Image`. It starts at
PC 4096 with the contest loader. Public key, message and signature start
at 32, 48 and 80. All verification work runs on RV64IM, including both
words of the final public-key comparison. Failure branches request
HALT with status 1. The final comparison returns status 0 on equality.

## Program and data

The image has 2,124 instruction words (8,496 bytes) and 106,496 data
bytes, 114,992 bytes in all. The first 21,248 data bytes begin at
`0xfe6000`. The 85,248-byte split decoder bank begins at `0xfeb300`.

| Entry PC | Block |
|---:|---|
| 4096 | Read the low 92 salt bits, HASH the tag-3 message packet and test the 5,713 by 75,723 quotient gate. |
| 4392 | Compute the four positions and select one of four path profiles. |
| 4728 | Read the five Uniform12 alphabets and form the 47 ring digits. |
| 5856 | Unpack both strips. Reject a nonzero residual high integer. |
| 6496 | Traverse the 46 rows, applying the five-way nonce at the quarter pair only. |
| 7420 | Climb from the owner root and supply the ordered pair for HT0. |
| 8176 | For each of four layers, check a 144-bit draw, unrank, test coverage, complete chains, hash the leaf and climb. |
| 12000 | Recover the second top node from the quotient, token, public-key residue and shared 19 bits. |
| 12276 | Run the three key-generation root calls, pack and compare. |

[VerifierImageCode](../src/VerifierImageCode.lean) and
[VerifierImagePath](../src/VerifierImagePath.lean) select instruction
ranges by old PC from the public [2,755 image](../src/Alias29Images.lean).
The old alphabet unpacker now addresses the data at the new base.
The ring uses the degree-seven row-1 nonce and owner header of
[Uniform2754CallsAddress](../src/Uniform2754CallsAddress.lean).
[VerifierImageChains](../src/VerifierImageChains.lean) places the
draw, rank, coverage and chain routines in a single loop. The verifier
requires coverage. The signing screen additionally counts zero starts.
The leaf step field carries the nonce through any second call. HT1 and
HT2 each use a second call. Parent hashes use a zero nonce.

## Wire choices

This implementation takes the sibling-remainder option in the
[wire reconstruction](reduction/CandidateWire2752.md#addendum-the-carry-source-decides-between-two-encodings).
Both strips and both field orders are little-endian. The low strip is
2,549 bytes followed by 203 bytes of high digits. Field 139 contains
`(topSibling >> 19) / (5 * 75723)`. Fields 140 through 143 contain the
leaf-sibling quotients by 54,398, 55,563, 55,713 and 55,304. Fields
1 through 143 are unpacked into 32-byte records from `0x2000` and
fields 144 through 179 from `0x5000`. Each record contains three
little-endian limbs and the path modulus, zero for a non-path field.

The path encoding makes one adjustment to that reconstruction.
[JoinLabelWords](../src/JoinLabelWords.lean) matches the **low 120
bits** of a Merkle node at an internal join. Write the sibling as
`x = low + 2^120 * digit`, with `digit < 131`. At modulus `m` a power
of two the field is `x / m`. Otherwise it is
`131 * (low / m) + digit`. The high radix for a 104-bit low strip is
`ceil(131 * ceil(2^120 / m) / 2^104)`. At `m = 131` this is **65,537**.
Using 65,536 loses part of the final group. The other high radices agree
with the reconstruction. [VerifierPathDigits](../src/VerifierPathDigits.lean)
proves the counterexample, recovery of every matched node, bounds on
the encoded digits, and fit in 2,752 bytes for all four path profiles. These are statements about the Lean functions for the path quotient, recovery and radix, not about the machine code that splits paths in the image or about the Python packer; the top join of the third hypertree layer and the leaf carries are outside that module.

## Reproduce

With the external Lean dependencies installed, run from the checkout.

```sh
lake env python3 tools/build.py VerifierImage2752
mkdir -p .build/verify
lake env sh -c 'LEAN_PATH=".build:$LEAN_PATH" lean --run tools/export_verifier.lean .build/verify'
(cd .build/verify && shasum -a 256 code.bin data.bin > SHA256SUMS)
python3 -B tools/check_verifier_image.py
```

The exporter writes little-endian code and data from the Lean image,
checking each instruction with the pinned decoder. SHA-256 sums are

```
2a6c653dbdee122cb6632f0d3e4c68ac95b03dfd5f2e44775206d1a4d996a728  code.bin
19c04e8db81bc1599b4cae8de66ff0ca1ec84e05abb76f55d6435108d111fee4  data.bin
```

The [reference checker](../tools/check_verifier_image.py) uses direct
integer arithmetic, the public alphabets and independent suffix counts.
Its default run exercises synthetic fixtures on all four profiles.
Pass `--pk PK --signature SIG` for raw input files and optionally
`--message MSG` to change the default 32 message bytes `20..3f` (hex).
For an external RV64 runner supporting `verify CODE DATA --pk HEX
--message HEX --signature HEX --hash-log LOG --regs --steps N`, add
`--runner PATH --directory .build/verify` to compare each request and
answer, both final words and the exit result. The runner must use SHA-256
on exactly the HASH query bytes, report counters and registers as JSON,
and end each log line with the hex request and answer.

### Guard row degree

The signer uses radix 135 for the first unary step after the seed in
row 45. The serial stores `e + 1` in bits 8 through 13. The seed has
lane 36, so that step has lane 35 and zero-based `e = 34`. Subsequent
steps use radix 131.

In the [verifier](../src/VerifierImagePath.lean), the inherited setup
includes 256 in x29 and sets x24 to x29 plus 34 times 256. The unary
loop decrements x28 before comparing it with x24, then uses the same
x28 in the packet. The verifier starts partway down the chain. For
guard digit 22 it starts at lane 35 and uses 135 once. For digit 21
it starts at lane 34 and uses 131 throughout. The checker exercises
both cases with the default message and salts 13 and 24.

## Scope of the checks

Lean proves image validity, size, table placement and execution of the
first 68 instructions for arbitrary inputs and oracle answers. That
prefix costs 215 cycles and one compression. With the test oracle, the
companion images' example (secret bytes `00..1f`, message bytes `20..3f`)
accepted in 142,320 instructions, 478,575 cycles and 2,257 compressions.
All 2,257 requests and answers agreed with the reference checker.
For arbitrary inputs and HASH, Lean proves [termination and the
resource bounds](VerifierBudget2752.md) for this verifier. The
[reference computation](VerifierReference2752.md) determines the
outcome and gives an exact count of 2,257 compressions on acceptance.
The honest keygen and signer still need to supply matching inputs.
