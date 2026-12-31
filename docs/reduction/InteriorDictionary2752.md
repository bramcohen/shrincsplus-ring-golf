# Reuse exact residue witnesses in Interior transport

The N supplier has 513 witness vectors of length 16, with only 87
distinct. The G supplier has 1,537 of length 32 with 259 distinct.
Use six and eight bits per component respectively. The largest indices
are 47 and 129. Use seven and nine bits per vector identifier.

In each of the two supplier namespaces add the following definitions.

```lean
def digit (w x i : Nat) : Nat := (x >>> (w*i)) % (2^w)
def expand (b n w dict len ids : Nat) : List (List Nat) :=
  (List.range len).map fun i =>
    let row := dict >>> (b*n*digit w ids i)
    (List.range n).map fun j => digit b row j

theorem expand_length (b n w dict len ids : Nat) :
    (expand b n w dict len ids).length = len
```

Unfold expand and apply List.length_map and List.length_range.
Store rows in order of first occurrence. Component j of row r is
stored at bit b(nr+j), so the extraction reads its original value.
The component and identifier bounds ensure disjoint fields. The
generator compares every reconstructed row with its original list.

The proof needs no trusted decoder. Keep the original cN and cG
statements, checks and residue starts. Use expand_length for the
residue intervals. By chunkOk_spec the accepted list at each offset
proves the existence of a dominating table row independently of how
the witness was proposed. Preserve the original joint and lag tables,
all twelve lag checks and both Certified conclusions. Thus all tariff
expressions remain unchanged, with zero μG difference. An empty
witness chunk alone proves no coverage, so keep the original lengths
64 or one, including the singleton endpoints.

## Size and stage 5 reconciliation

Run `python3 -I -B docs/reduction/scripts/InteriorDictionary2752.py` on
the original main transport files. Pass a fresh directory to write both
proposals. Define the decoder once in the N module, already imported
and opened by G. The two-line report has SHA256
`c040373eb2a10f50f082e4d57cacb2d24fbde4f060bd0d7e6f4f9cba0bf87fe5`.
Source SHA256 values are
`654015d498603d968b9f3ba2a9533254821d4f8277a01b74d12bfc5fae17d453`
for N and
`449f508389bfed90c5d1bc48742dc7db308926258b5d649ba9cea838f5d5c94c`
for G. The generator checks all 2,050 rows and keeps all kernel decision
sites, with axiom reports on every theorem. Kernel validation remains open.

The two files shrink from 295,303 to 65,286 raw B. Replace only their
215,376 planned B in [stage 5](FullRoute2752.md), leaving 1,433,464 B.
A [pooled route](InteriorPoolRoute2752.md) could also replace Ticks and
the 25 Ticks_q files at 7,278 + 569,063 B, conditional on redirecting
InteriorBandSchedule and every downstream caller. Add 10,565 B for
Pool, PoolPair, Flag, Six and the aggregate proof at fb054d7bd. This
leaves **867,688 B**, still 201,367 B above the target before concrete
pool and coverage certificates. Do not double count Front sieve files
or omit InteriorBands from the separate residual ledger. The old strict
grid [numerical replay](InteriorPool2752.md) justifies testing this
route, without any tariff credit.
