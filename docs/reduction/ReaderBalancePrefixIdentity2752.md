# R.12.4 proposed row counts and actual balance

The count in [ReaderBalanceCount2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/6db06e864f6f1a9afb8d31e0338fc79442618e7c/docs/reduction/ReaderBalanceCount2752.md)
can be expressed on any snapshot stream. The full prefix runs from launch zero.
A present sign or done snapshot still spends one tick.

Work in `Uniform2754.Compiler.Tape.ReaderService` with
`{sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}`. Use the existing
`Proposal`, `Snapshot`, `ticksAt`, `PrefixBudget` and `balance`.
The count should use the row **after** `proposed` applies its forced choices.

```lean
def proposedRowCount (j : ShrincsGolf.Query) (c : Proposal sz K)
    (v : Fin q → Snapshot sz K) (row : Fin 14) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    if hi : i < q then
      if (proposed j c (v ⟨i, hi⟩)).row = row then 1 else 0
    else 0
```

With `j : ShrincsGolf.Query`, `c : Proposal sz K` and
`v : Fin q → Snapshot sz K`, use the following propositions.

```lean
theorem proposed_ticks_row_count (n : ℕ) (hn : n ≤ q) :
    (∑ i ∈ Finset.range n, ticksAt j c v i) +
        proposedRowCount j c v 11 n =
      n + proposedRowCount j c v 12 n + 2 * proposedRowCount j c v 13 n

theorem prefixBudget_iff_row_count :
    PrefixBudget j c v ↔ ∀ n ≤ q,
      proposedRowCount j c v 12 n + 2 * proposedRowCount j c v 13 n ≤
        proposedRowCount j c v 11 n

theorem balance_row_count (x : K × Coord → Label) (d : Tape q)
    (h : PrefixBudget j c v) (n : ℕ) (hn : n ≤ q) :
    balance j c v x d n + proposedRowCount j c v 12 n +
        2 * proposedRowCount j c v 13 n =
      proposedRowCount j c v 11 n
```

For one proposed bid, `Bid.ticks` in `Uniform2752ReaderIncidence`
reduces its tick count to `actionTable2752`. Rows 11, 12 and 13
spend zero, two and three ticks respectively. Every other row spends
one. Thus ticks plus the indicator of row 11 equals one plus the
indicator of row 12 plus twice the indicator of row 13. Prove the
finite row table identity once by reduction on `Fin 14`.

At prefix zero the three sums vanish. In the successor step
`n + 1 ≤ q` gives `n < q`. Apply `Finset.sum_range_succ` to the four
sums and simplify their last summands at that index. Add the
single-bid identity for `proposed j c (v ⟨n, hn⟩)` to the induction
hypothesis and rearrange. The prefix-budget equivalence follows by
natural-number cancellation at each prefix. The balance identity
follows by adding `balance_eq j c v x d h n hn` to the accounting
argument and cancelling the shared tick sum.

For the installed row 7 proposal take
`j = padding` and `c = seedBid c₀` with
`∀ es rel r, (c₀ es rel r).row = 7`. Cases on `proposed` give row
11 on none, rows 0 or 6 on the forced present choices and row 6 or 7
on the `seedBid` branch. The counts of rows 12 and 13 are zero, and
the count of row 11 counts precisely the missing snapshots. The
prefix budget follows immediately, so `choice_eq` identifies the
actual guarded choice at every full-horizon index. Restricting this
equality to `Suffix.idx` preserves the balance available from the
launch prefix.

These statements require a stream and a proposal. The installed
feasibility and coverage proofs still need the intended response
family, the row choice, and its fee and mark witnesses.
