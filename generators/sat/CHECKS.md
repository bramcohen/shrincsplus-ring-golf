# Direct census checks

Use the proposal directory produced by the recipe in README.md. With
`T` pointing at its scratch directory, run from the repository root.

```sh
timeout 60 python3 -B generators/Uniform2754SatPool.py "$T/lean" --through 28
timeout 240 python3 -B generators/sat/full.py "$T/lean" --data "$T/proposals"
```

For one load, add `--first 7 --through 7` to the second command. Keep the
pool generator at 28. The generator reads the terminal CSVs in the
parent of the proposal directory. Supply `--terminals DIR` when they are
elsewhere. Generated modules go on the same Lean search path as
the terminal tables, the rate caches and the direct fee module. The full
generator checks each emitted module against outputs.sha256.

The prefix below is `Uniform2754ChainLateProofSat`. For a staged build,
check these suffixes in order.

* `Rates4Read` checks the middle rates against the cached channels.
* `N7W16B5Rows` checks the fine and pooled prices for block five.
* `N7W16B5Step` connects those prices to the next page using the rate proof.
* `N7Catalog10` checks the indexed prices against all four terminal pages.
* `N7W16B10Step` checks the last page against the terminal invoice.
* `N7W16Bound` follows all eleven pages for one width.
* `N7Fees` converts the three numerators to the direct fee bounds.
* `HighLoads` collects the fee bounds for loads seven through twenty-eight.
  Its theorem requires the checked fixed matrices.

The layout is shared by width and by late block. A proposed address always
undergoes a key comparison. A missing continuation is permitted only where
the corresponding rate vanishes. The proposed pooled total and suffix are
checked separately for each flag and count. The last four date columns of
each active block use the same kept or pooled choice.
