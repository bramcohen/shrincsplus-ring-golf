# Smaller per-band certificates for the interior sum

**Conditional paper bounds and integer replay.** For the
[selected grid](Uniform2752InteriorFrozen.md#selected-schedule-with-208-sieve-evaluations)
at `542a0b5a8`, the [generator](scripts/Uniform2754WorkerThreeInteriorCheap.py)
reproduces all 9,704 cases and compares each new numerator Y to
the corresponding original X. Every comparison passes, including
the nine zero ceilings. Keep one profile throughout a run.

| Profile | Guard | Slot charge | Upper Y/X for X > 0 | Band ticks | Including spill | J in µG, up |
|---|---|---|---:|---:|---:|---:|
| `binary` (default) | Strict growth | 15 bits, one exclusion | 0.975639 | 2,274,950,229 | 2,278,702,757 | 2,173.140295 |
| `affine` | Strict growth | 20 bits, up to seven | 0.941740 | 2,220,773,147 | 2,224,525,675 | 2,121.473003 |
| `private` | Private bits | Same as affine | 0.941181 | 2,216,172,174 | 2,219,924,702 | 2,117.085173 |

The default is the Packed row of [BandRebalance](BandRebalance2752.md).
That note's Strict OR row uses an earlier scalar trial. Here all
three evaluations use packed integers. The 3,752,528 spill ticks
are charged once across the 75 width/load pairs. Use 2²⁰ ticks
per µG.

**Using the smaller J requires new tick proofs.** The original
per-band comparisons alone give 2,526,828,315 band ticks plus
spill, or **J ≤ 2,413.35 µG** under the physical and program
hypotheses of [BandSchedule](BandSchedule2752.md) and
[BandBalance](BandBalance2752.md). The table gives sums when each
Y replaces X and the ticks are recomputed. No Lean certificate or
kernel timing for these new rows is claimed here.

## Replay and tick files

Use Python 3.11 or newer from the repository root with the
[plan](../../src/Uniform2752InteriorBandPlan.lean) and
[original tick inputs](scripts/Uniform2752InteriorBandTicks.sha256)
on main. This command runs all three profiles and verifies the
[output manifest](scripts/Uniform2754WorkerThreeInteriorCheap.sha256).
For the default alone use just `binary` in the outer loop and omit
the final whole-manifest check. The generator always checks the
four hashes of the requested profile before writing.

```sh
set -eu
driver=docs/reduction/scripts/Uniform2754WorkerThreeInteriorCheap.py
work=$(mktemp -d)
for profile in binary affine private; do
    for i in 0 1 2 3; do
        python3 -IB "$driver" --profile "$profile" --shard "$i" > "$work/run$i" &
    done
    wait
    python3 -IB "$driver" --profile "$profile" --work "$work" --combine "$work"/run?
done
manifest="$PWD/${driver%.py}.sha256"
(cd "$work" && shasum -a 256 -c "$manifest")
```

With no `--shard` or `--combine`, one process recomputes every
case. For example `python3 -IB "$driver" --work "$work"` produces
the four binary files. The name binary refers to the slot rule.
All output files are ASCII. For a quick test `--group 1964` on
the default prints `1964 4 639342949174660952401824`.

The temporary shards are split by load for reuse of price tables.
Each line contains the zero-based group i, endpoint e and Y.
The combiner checks keys and ceilings and relies on the saved
arithmetic. The digest covers these triples with single spaces and
a final LF per line in plan order, endpoints increasing.

| Profile | SHA-256 of ordered triples |
|---|---|
| binary | `b844949eacf0f098625849cba4557b66e0209f45b7382900b25507d3650f0d52` |
| affine | `6d6bd54d6aa88b08c88abf1a5d0f18d1825fce12337949aa73c11dedd5a5dbed` |
| private | `261be731b3a23ba6f5f69f14e5171bd3bffc04bfe3dd44717218d0f0f0f385e9` |

The four files `$work/$profile/part0` through `part3` use the
[band generator's format](scripts/Uniform2752InteriorBandTicks.py).
File number i mod 4 receives the line

    i e Y ceil(weight(u,q) · Y / (u^q · 2^200))

in that order. The plan, cases and predecessor rule are unchanged.
These files supply new numerator and tick inputs. The original
generator hard-codes its old band sum in `collect` and its old
total in `final_module`. A new Lean table generation must use the
corresponding **two** sums above and prove the resulting per-case
and total inequalities. No generated rows are needed in this note.

After replacing the original Lean rows, use `--no-reference` on
each command to regenerate from the fixed plan without reading
those rows. This still checks the output manifest and the new
tick sum on a complete run. It skips the comparison to the
original X and says so in the output.
