# Scheduling projected sources with 4 GiB reserved on a 24 GiB host

**Peak update.** Withdraw the memory feasibility inference. See
[WholePressure2752](WholePressure2752.md) for omitted observations.

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPP384 | graph, high | astra-w20 | WholeBundles2752.py --packed | 0 | +59392 | −1250.20 |
| WPP378 | graph, high | astra-w20 | same with --pc | 0 | +59392 | −1306.60 |

Alternatives replacing WF416. Each prices only the 29 split
parts at 2048 B and the change from 517 launches at 9.40 s.
Keep parent source trades once. Only WPP378 fits 380.
Both plans use the refreshed observations and assumptions of
WholeFresh2752. Neither revives the original WB378 schedule.

## Packing invariant

Form up to four bundles at a time. Each newly ready name
with predecessors in this round is locked to their common
bundle. If two predecessor bundles differ, defer it until
the next round. Thus every accepted dependency either belongs
to a completed round or precedes its user in the same bundle.
The first ready name always fits an empty bundle, even when
oversize. Each round consumes at least one name. This proves
termination on the finite DAG and gives independent bundles
within each round. Dispatch on **two workers** using the actual
bundle edges, with no barrier between rounds. Four choices
reduce stalls when one worker finishes early. On the PC input
two choices gave 374 launches but only 93.56% weighted use.

## Projection

Start with the 8695 original S names from SourceStructure2752,
before its aggregate import allowance. Use only surviving names.
For PC allocate the 1553680 B target of ReaderCombined2752 at
0b121828e across the 524 Step files in proportion to their
3476094 projected bytes. Split parents proportionally to raw
part sizes, then restore the split allowance. In both allocations
use differences of floored cumulative shares, which telescope
to the exact total. Add 12 B per S dependency including internal
edges. Retain raw sizes elsewhere. Substitute this projection
only in the 12288 per byte memory term. Retain observed RSS
excesses, 32 MiB per member, 7 GiB per process, raw work
weights and the original byte column in the schedule.

| Plan | Projected B | Edges | Weighted finish / use | Unit finish / use | Active peak B |
|---|---:|---:|---:|---:|---:|
| WPP384 | 59779830 | 5400 | 9439 / 96.79% | 196 / 97.96% | 21474340864 |
| WPP378 | 57857416 | 5296 | 9463 / 96.54% | 193 / 97.93% | 21474172928 |

Total weight 18272. Both files cover 12075 distinct names once.
Checking each start against prerequisite finishes and summing
peaks over half-open active intervals at those starts suffices
since only starts increase load. Maximum concurrency two.
Five jobs exceed 10 GiB. TopAllowanceCheck runs alone at
13.6133 GiB. Retain admission control. The RAM model has
less than 1 MiB slack above its active peak in either case.
Shorter text may leave elaboration memory unchanged. PC may
also move helpers or change the graph. Repack on measured
sources before relying on these estimates.

## Reproduction

Run SourceStructure2752.py with its input directory and a
second argument FILE for the per-name projection. SHA256
3290c67306bd7bdfb0f9eef3d634944e4b2083feddc8dbfce4ab7f747ea06075.
Use WholeFresh2752 instructions for WholeBundles2752.py
with --shard --update and add --packed=FILE. Repeat with
--pc. Output TSV SHA256 in table order

    94fc70332a304c7b9f7fe636757cd276295b89aa911880eb5ca046f7db394c19
    c6fcc504deb01f6f743067eed27ee4809f138f7f89c5846ec06674404101afbf
