# Child repair: what the offset version of the line check has to state

**Status: specification for a Lean statement. Reproduced numerically at the 2,753 parameters by a
second reader on 22 Dec; nothing here is proved in Lean, and the tables must be regenerated for the
candidate.** Checklist item 1.3a.

## Why offsets

With the count screen the strict signing budget does not close on the committed child tables when
every tangent line is taken with offset zero: the least fees for the three lower trees come out
above the declared ones. It closes when ten linear nodes are allowed a nonzero offset function
`k : ℕ → ℕ` in the tangent bound. The ten nodes are, by tree and modulus:

| tree | moduli of the nodes with a nonzero offset |
|---|---|
| Low0 | 32, 64 |
| Low1 | 32, 54, 128, on both arms |
| Low2 | 32, 60 |

Nodes with a larger modulus keep `k = 0`. At a node with offset, `k(s)` is the floor of the slack of
the line at grid point `s`; at `s = 0, 1` (not grid points) `g = 0` and `k = 0`.

## What was checked numerically

For 20 linear nodes, 611 lines and 1,019,671 (line, grid point) pairs, over the whole grid
`s = 2, …, 2C` with no thinning:

    G_s · scale ≤ intercept + slope · (p_s − m · k(s))

holds everywhere, with minimum slack exactly zero. The rounded-up tail and excess recurrence was
compared with exact integers at all 63,712 (n, threshold) entries of the ten nodes, and for every
line and `b = 1, …, 16` the overhead satisfies

    H ≥ S · ((b − 1) + Σ_{i < 2C} excess(m, (i+1)/2, b + k(i+1)))

in exact rationals. All row amounts were recomputed; the resulting top tables are monotone, at most
2⁹⁶ and at most the committed arrays. The order is bottom-up with no circularity: a node reads only
children with a lower index, and each child is rebuilt before a parent reads it.

## What Lean has and what it lacks

`tangent` in [Uniform2752ReuseStopped.lean](../../src/Uniform2752ReuseStopped.lean) already takes an
offset function. Its two numeric premises are exactly the two displayed checks:

* `line : ∀ i ≤ C, g i ≤ u + v · (pairs i − m · k i)`
* `bound : ∀ i < C, E[(len_i − (b + k (i+1)))⁺] ≤ extra i`, with `extra i = excess m ((i+1)/2) (b + k (i+1))`.

What does not take an offset:

* the line check and `approved` (the Boolean check a table of lines is run through),
* `envelope` in [Uniform2752ReuseLines.lean](../../src/Uniform2752ReuseLines.lean), which instantiates
  `tangent` at `k = 0`,
* `fits` and `rowsOK` in [Uniform2752ReusePrefixFee.lean](../../src/Uniform2752ReusePrefixFee.lean),
  which use one shared overhead `d` for all lines of a node.

So for the ten nodes the existing `linear` step does not apply. The statements wanted:

1. a line check indexed by an offset function, with `k = 0` recovering the present one;
2. `envelope` for an arbitrary `k`, from `tangent`;
3. `rowsOK` with a line-specific overhead in place of the shared `d`;
4. `linear` from 1–3, with the child tables as the arrays the child proofs are about (the recomputed
   ones, not the committed ones).

For constant nodes above a changed child the hypotheses of the present `linear` are met with new
intercepts and amounts; only the row's line index has to be regenerated.

## Not established

* Statements 1–4 are in [Uniform2752ChildOffsets.lean](../../src/Uniform2752ChildOffsets.lean) with the offset and the per-line overhead as parameters; the overhead condition has an exact integer check in [Uniform2752FitsOffsets.lean](../../src/Uniform2752FitsOffsets.lean); there are no regenerated tables for the three lower trees.
* The 26-level step recurrence of the checking script was not compared line by line with the Lean
  tariff theorem; it reproduces the 26 inequalities of both declared sheets.
* All figures above are at the 2,753 parameters. At the candidate the moduli at depth 2 and deeper
  differ, so the set of nodes that need an offset must be recomputed.
