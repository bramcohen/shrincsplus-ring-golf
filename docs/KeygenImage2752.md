# Executable key generation for the 2,752-byte profile

[KeygenImage2752.lean](../src/KeygenImage2752.lean) defines
`Alias29.U2752.Keygen.Image2752.image`. The signature size is 2,752 bytes.
The keygen image is **714 RV64IM instructions, 2,856 bytes**. Its data
section is empty. All schedules and constants are encoded in instructions.

## Regeneration

From the repository root, using the pinned Lean environment, run

```sh
python3 -B generators/keygen_image_2752.py
python3 -B generators/keygen_image_2752.py --check --out build/keygen
(cd build/keygen && shasum -a 256 -c ../../data/KeygenImage2752.sha256)
python3 tools/build.py KeygenImageChecks
python3 -B tools/check_keygen_image_2752.py
```

The first command writes the Lean module and
[checksum manifest](../data/KeygenImage2752.sha256). Omit it to check
a fresh checkout. The second compares both tracked files against a
fresh generation. The export contains the module, little-endian
`code.bin`, zero-length `data.bin` and `SHA256SUMS`. The
[generator](../generators/keygen_image_2752.py) uses the shared
[hypertree code](HypertreeImage2752.md) and three existing Lean instruction
blocks. There are no private inputs.

## Entry and result

Use the [2,752 layout](../src/Admission2752.lean) with the 32 secret
key bytes at address 0. The machine starts at PC 4096 with x2 set to
16,777,216. The eight-word prologue calls the HT3 routine at 4424 with
tree index 0. The legacy heap, metadata and profile arguments are set
for the entry convention. The generated code uses its own scratch
layout and never dereferences the metadata or profile pointers.

HT3 draws grouped coefficients from secret key bytes 16–31, evaluates
the 22 chain starts of each of 412 leaves, and retains their terminal
triples. Each requested nonce hashes that triple. The lazy scan keeps
the selected root children and the list pointers used by signing. If
neither pass selects a pair, it applies the three-call root to the zero
pair as specified by [kgPlan](../src/Alias29PkExecution.lean).

The return PC is 4128. [RootPackets](../src/KeygenRootPackets.lean)
issues the merge and two repeats. [RootPack](../src/RootPackSteps.lean)
computes `pkRootOf` from the final answer and both selected nodes.
[The final stores](../src/RootPackKeygen.lean) write the public key at
32–47 and set up HALT at PC 4420.

## Reproducible fixture

Use secret bytes `00 01 … 1f` in address order. For testing, answer
each HASH with SHA-256 of its exact input bytes, in digest order.
[The independent checker](../tools/check_keygen_image_2752.py) uses
Python integers, ordered lists and the existing census visit function.
It checks the first-pass fixture. It can also compare an external
runner's output with `--pk FILE` and its complete transcript with
`--hash-log FILE`. The trace must have one line per HASH ending with the
input and answer as two lowercase hexadecimal fields. For binary replay
use `--transcript FILE` to emit the concatenated query/answer pairs.
Use only public test keys for tracing.

| Measurement | Fixture |
|---|---:|
| Group coefficient queries | 447 |
| Chain steps | 380,276 |
| Tip and internal node calls | 14,797 |
| Final root calls | 3 |
| Total HASH calls and compression blocks | 395,523 |
| Left and right entries examined at the root | 735 and 734 |
| Instructions through HALT | 43,281,792 |
| Cycles | 103,278,627 |

The public key in memory order is
`cc4f46ba350f577fb184f3de2dafcc42`. A separate execution with Lean's
instruction semantics matched the runner's transcript, counts and
output. The [pricing model](KeygenPrice2752.md) counts 412 first
tip calls in its fixed prefix. That gives 381,135 fixed blocks and
14,385 search blocks here, plus the final three. This run exceeds
395,263 by 260 blocks. The contest budget is an exponential moment,
so a single execution cannot settle the budget.

## What Lean checks

[KeygenImageChecks.lean](../src/KeygenImageChecks.lean) establishes the
image size and layout, decoding of every word, the eight-step transition
from the contest loader, the first address of the tree, and equality
of the finalization words with the existing proved blocks. Given
the return PC and the four node limbs, `finish` proves a `FinalPath`
with three one-block queries and at most 94 ordinary cycles before
the halting ECALL.

The tree's full functional simulation, deterministic termination and
cycle bounds for all inputs, and the keygen budget moment remain open.
