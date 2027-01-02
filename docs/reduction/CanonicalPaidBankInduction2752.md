# The bank is present at every live canonical keyed cut

Use the installed keyed views `treeK sk` and `markK sk`. The induction claim
is the following statement, for each fixed sample and natural-number cut.

```lean
theorem canonical_cut_bank {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x)
```

`canonical_initial_bank` proves the base. A live successor has a live
predecessor because `segmentLive` preserves `none`. At the preceding live
level split on the actual physical selector. When it is `none`, `kind_skip`
gives `physKind = .skip`, so apply `canonical_bank_skip`. When it is
`some p`, construct the exact A5 launch using that equality directly.
The proof of `canonical_shared_launch` already uses the shared hypothesis
only to obtain this selector equality, so keep its public statement as a
corollary of the selected form.

## Locate the end of the actual paid tape

Write `c` for the current canonical time, `d` for the following canonical
time, `a = c + 13` for the fuel immediately after the original HASH, and
`h = hashOf x`. The current cut is open. Apply the installed scan's
`call.execute h 0` after this cut. It places the global run at the exact
`reply` endpoint at `a`, open. Rewrite the selected launch's empty-query
tail to start at that global state. Append the native tape from
`a5_paid_bank_return`, using the induction bank with its keyed tree and
the launch's equality for its old state. Rewrite the tape and its
off-message property with the launch's hash and entry equalities.

This gives one tape from `a` of native length `n`, with no messages from
the original entry. Its endpoint lies at `b = a + n` on the global run,
open by `timed_calls_after`. The branch endpoint is an issued terminal,
the reject PC, or a retained scan at counter `i+1` and level `j+1`.

## Exclude terminal outcomes when a successor cut is live

The following cut at `d` has a Ready predicate and satisfies `c < d`.
Hence `a ≤ d+12`. Its actual message query is inside the raw prefix
ending at `d+13`.

If the tape ends at an issued halt, extend its raw trace to
`max (d+13) b`. The issued state contributes no queries at any fuel.
The raw trace from `a` up to this bound is therefore still off-message,
and `no_ready_overlapping_scan_free_prefix` excludes the Ready at `d`.

If the tape ends at reject and `d ≤ b`, use
`no_ready_overlapping_reject` with the actual tape to `b`. If `b < d`,
both `d+12` and `d+13` have the same compression count as `b` by the
stable reject clock. This contradicts the one compression between those
fuels forced by `ready_clock` at `d`.

## Identify the active successor cut

In the remaining branch the `ScanKept` witness at the endpoint gives
`readyOf` at `b`, after rewriting the launch's entry, tree, hash, mark,
counter and level equalities. The history can be existentially hidden in
`readyOf`. Its same witness supplies the bank after rewriting the tree.

At `b`, the next scan has exactly twelve ordinary preparation steps.
Their raw query list is empty, by `call.prep.execute 0` and `calls_map`.
Append these to the paid tape at its actual endpoint. Its raw calls up to
`b+12` are therefore all off-message. For any `c < r < b`, we have
`a ≤ r+12` and `r+13 ≤ b+12`. The overlap lemma excludes every
same-counter Ready at `r`, at either prospective level. The endpoint
`b` itself is a candidate at level `j+1`. If `d < b`, the earlier
exclusion contradicts the live candidate at `d`, so `b ≤ d` and
`b < CYCLE_LIMIT`. Use `Cuts.next_at` with the right candidate and
the earlier exclusion to identify `d = b`. The bank at the actual
endpoint is now the bank at the next canonical cut.

Consequently the bank premise of `canonical_shared_last_no_ready` is
a theorem for the keyed views. Its conclusion applies to all keyed live
shared cuts with level 14.
