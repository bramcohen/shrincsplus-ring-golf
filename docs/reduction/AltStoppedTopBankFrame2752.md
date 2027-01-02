# Preserve the startup bank across the existing HT3 heap simulation

The stopped driver needs the initial bank at the same return that
supplies its queries and the selected pair. The older proof produces
the bank by a second HT3 walk. The existing heap simulation can
certify the memory frame directly.

## Exact allocation end

The installed top frames use `HT3.Frames.lists`, with capacity zero at
frames 0 and 1 and `Uniform2752.Top.cap j` thereafter. For each index
below 824, `next_list_eq` and `out_eq` give

```
(lists (j + 1)).toNat = (lists j).toNat + 72 * capacity j.
```

The exact sum of capacities at 2 through 823 is 59,570, so the end is
`0xc0000 + 72 * 59570 = 0x4d7210`. A closed check of `lists 824`
verifies this value directly. For `j < 823` use
`out_before_lists` with frame 823 and then the last
`next_list_eq`. For `j = 823` use only `next_list_eq`. Thus

```lean
∀ {j : Nat}, j < 824 → outAt j + 8 * capacity j ≤ 0x4d7210
```

Every physical output word and record slot in the top walk is below
`0x800000`. This stronger inequality is important because the
previous public estimate 9,216,192 is above the start of the HT0
buffer. The bank frame cannot follow from that estimate alone.

## Carry in the unmetered and metered walks

Extend the local `Protected` address predicate with
`0x800000 ≤ p.toNat`. There are now four cases, the low caller
addresses, the middle caller addresses, high addresses including the
bank, and the saved link. The existing proof of `protected_ranges`
still gives its first disjunction and can replace `0xff6000` by
`0x800000` in its second one. With the exact allocation bound, the
same `protected_writes` and `protected_away` prove no touch. A frame
cursor at offset 24 is below 0x800000 by `frame_nat`, so it also
cannot touch a newly protected address.

Add `bank : ∀ p : Word, 0x800000 ≤ p.toNat →
s.getMem p = E.getMem p` to `SignerHeap.Kept E s`. The entry `E`
here is the leaf return state, where the bank has already been
written. On the straight transition to the seek, the nine port
instructions only write the two named packet words. Neither is at or
above 0x800000. The frame installer writes only from `base 1`
through `base 824`, all below 0x800000. Compose the two equalities
from `Ports.frame` and `Heap.outside` to initialize the invariant.

For each transition, use the existing `Kept.move` memory-preservation
argument at the newly protected address and compose it with the
incoming bank equality. The full-pass fills use `protected_touch`.
Tip completion uses `protected_away`, and internal completion uses
`protected_out`. Both terminal branches preserve the field by
ordinary memory equality. Their `Status.kept.bank` therefore carries
the exact bank from the leaf return to the real top return. The
metered variants already call these same frame lemmas.

The remaining initial-bank supplier can start from the unchanged
leaf-builder endpoint. `HT3Coeff.signer` gives the marked bank at the
same endpoint after the nine port instructions. Use the trace
uniqueness and the backwards port frame exactly as in
`banks_at_return`. Move that proof to a thin import with
`BootZero`, `StartupBanks`, and `startupOfBuilt`. To join it to
`seek_of_tree`, its four entering instructions must give the actual
same leaf input across the legacy and installed windows. This
comparison and the post-choice boot projection are separate from the
heap invariant above. The tighter frame claim does not require a new
cycle or compression estimate.
