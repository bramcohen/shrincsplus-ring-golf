# Three executable RV64 images for 2,752-byte signatures

[Images2752.lean](../src/Images2752.lean) defines one concrete
`Alias29.U2752.images2752 : ShrincsGolf.Submission`. All three images
use the same [layout](../src/Admission2752.lean) and the same hash
oracle. Keygen and signing share the [HT3 generator](HypertreeImage2752.md).
Signing enables extra stores for chain marks.
The signature uses the sibling-remainder variant and the corrected
[modulus-131 path radix](VerifierImage2752.md#wire-choices).

| Program | Instructions | Code bytes | Data bytes | Total bytes |
|---|---:|---:|---:|---:|
| [Keygen](KeygenImage2752.md) | 714 | 2,856 | 0 | 2,856 |
| [Sign](SignerImage2752Run.md) | 7,964 | 31,856 | 40,960 | 72,816 |
| [Verify](VerifierImage2752.md) | 2,124 | 8,496 | 106,496 | 114,992 |
| **Total** | **10,802** | **43,208** | **147,456** | **190,664** |

## Scope of the Lean results

* `images2752_admission` proves `Submission.Admission` for these exact
  images. It checks both the strict per-image size limits and the buffer
  layout. `images2752_bytes` gives the total size.
* [Verifier limits](VerifierBudget2752.md) bound every verification run
  by 502,029 cycles and 2,257 compressions. This also meets the earlier
  542,914-cycle target and the 550,400-cycle allowance.
* [Reference.verify](VerifierReference2752.md) characterizes acceptance
  and rejection on every input. Acceptance uses exactly 2,257 compressions.
* [KeygenImageChecks](../src/KeygenImageChecks.lean) checks the loader
  entry and the finalization path given the tree's return state.
  [VerifierImage2752](../src/VerifierImage2752.lean) checks the loaded
  tables and the digest prefix for arbitrary inputs and oracles.
  [VerifierPathDigits](../src/VerifierPathDigits.lean) proves the
  quotient arithmetic and the wire capacity for the four path profiles.

The verifier result leaves honest agreement, termination of keygen and
signing, and the two compression moments separate. The programs are
experimental. Use only public test keys with the test tools.

## Build and run

From the repository root with the pinned Lean toolchain and dependencies,
run the following commands. The [exporter](../tools/export_images2752.lean)
reads the three Lean images, checks each instruction with the pinned decoder
and emits little-endian code and raw data. Keep the empty keygen data file.

```sh
lake build +Images2752 +VerifierPathDigits
lake env lean --run tools/export_images2752.lean build/images2752
(cd build/images2752 && shasum -a 256 -c ../../data/Images2752.sha256)
```

Use `sha256sum -c` where `shasum` is unavailable. On macOS compile the
[test runner](../tools/rv-run.cpp) with the first command. On Linux use
the second command with OpenSSL development headers installed.

```sh
c++ -O3 -std=c++17 tools/rv-run.cpp -o build/rv-run
c++ -O3 -std=c++17 tools/rv-run.cpp -o build/rv-run -lcrypto
```

The [interoperability test](../tools/check_images2752.py) runs keygen,
sign and verify in fresh machines. It flips one bit of the public key,
message and signature separately and requires three nonzero HALTs.
The default cases 0, 1, 16 and 17 cover all four tree shapes. For the
larger run, pass `--count 128`. The optional `--keep` directory receives
the public vectors.

```sh
python3 -B tools/check_images2752.py build/rv-run build/images2752 --keep build/vectors
python3 -B tools/check_images2752.py build/rv-run build/images2752 --count 128 --jobs 4 --jsonl build/runs.jsonl
```

By default the runner uses SHA-256 of the exact query bytes as a deterministic
answer function. It reports guest exits in the JSON `reason` field.
The process exit status indicates host-side errors. For the default
fixture the secret bytes are 00 through 1f and message bytes 20
through 3f, both in ascending order. Subsequent fixture inputs are
derived from the public case number by `fixture`. To run case 0 directly
with freshly exported images, use a new directory for the two outputs.

```sh
cd build/images2752
../rv-run keygen keygen.bin keygen.data --out pk
../rv-run sign sign.bin sign.data --out sig
../rv-run verify verify.bin verify.data --pk @pk --signature @sig
```

The public key is `cc4f46ba350f577fb184f3de2dafcc42`. The 2,752 signature
bytes have SHA-256
`b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85`.

### Choosing a test oracle

Pass `--oracle-seed HEX` to use `SHA256(seed || query)` for each HASH.
Supply exactly 64 hexadecimal digits in byte order, without a prefix,
spaces or a file name. An all-zero seed still adds 32 bytes. Use the
same seed for keygen, signing and verification so that repeated queries
get identical answers across processes. Varying the seed selects another
deterministic test function. These samples do not establish a bound over
a random oracle.

The seed stays outside guest memory. The hash log records the original
query and the resulting answer. Only guest query bytes count toward
compression blocks and cycles. `output_sha256` always hashes just the
output bytes. Run `python3 -B tools/test_rv_run.py` from the repository
root to check these conventions with a small RV64 test program.

For the [per-key diagnostic and exact Lean reduction](SigningMoments2752.md),
keep a public test key fixed and vary both the message and the test
function across trials.

## Measurements on the exported images

The measurements below used the signer before the
[history return fix](SignerImage2752Run.md#return-from-the-coordinates-call).
The code size and data are unchanged. Runs that take a history
skip can differ.

All 128 honest runs accepted. All 384 one-bit changes were rejected.
Profile counts were 83, 5, 39 and 1 for profiles 0 through 3. Accepted
runs used exactly 2,257 compression blocks and 477,786 to 482,927 cycles.
Case 0 used 478,575 verification cycles.

| Program | Minimum blocks | Maximum blocks | Mean | Exponential equivalent | Budget parameter |
|---|---:|---:|---:|---:|---:|
| Keygen | 390,786 | 398,506 | 394,849.9 | 394,882.9 | 395,263 |
| Sign | 3,464,669 | 4,253,854 | 3,711,878.4 | 3,749,963.6 | 3,744,996 |

For a sample of counts N and budget B, the exponential equivalent is
`(B / 16) * log2(mean(2^(16 * N / B)))`. The signing sample exceeds
its parameter by 4,967.6 blocks under this statistic, down from
13,931.1 before [reusing chain marks and generating owner entries on
demand](SignerImage2752Run.md#savings-against-the-original-image).
The arithmetic mean alone misses the contribution of the longer runs.
These measurements vary the keys and messages under a fixed deterministic
test oracle.
[CompressionBudgets](../src/ShrincsGolf/Statements.lean) requires a bound
for each key over random messages and the random oracle. The sample
cannot establish that bound or refute it.
