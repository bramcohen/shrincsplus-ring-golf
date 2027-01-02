# RS-23. What the root-child potential can replace

## Result and correction to the estimate

The proposed numerical balance already exists as budgetAt in
SignLogCapChildHitBudget2752. It can share one transition lemma between
an arrival and a return. It cannot replace the physical SlotBanks field.
At height H choose a root child j = 2 and count c j = 1. A singleton
pointer list containing L.slot j 1 has the same length as one containing
L.slot j 0 but fails BankSlots at n = 1 because slots are 32 bytes
apart. This is a counterexample to the length implication, and makes no
claim that a failing list is reachable. Even preserving every list
length does not prove the cross-bank inequality of terminal pointers.

The estimate of 177 KB was based on all 476 Child, Low and Walk modules.
Only 18 Child modules and no Low or Walk modules mention any of the
identifiers SlotBank, SlotBanks, BankSlots, BankReturn, bankStep,
bankArrival, walkBanks, slotFrame or slotHeld. At 91a2f80a1 these 18
occupy 80,366 raw bytes, including headers. The six ChildBank files
total 26,523 bytes. This is a lexical scope measurement, not a packed
savings estimate. I withdraw the 177 KB forecast.

## One update for the pending and returned configurations

Use the variables and namespace in SignLogCapChildSpent2752.

```lean
theorem spent_root_move (lo : 2 ≤ j) (near : j < 4)
    (keep : ∀ i, 2 ≤ i → i < h.count →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + 800
```

The height gives 4 ≤ h.count. Apply spent_change at j. Every
other index retains its occupancy, and every internal frame retains
its tested counter by tested_same on keep. At j there is no twin term
since j < 4, and no leaf term since j < h.count. The difference is
exactly 800 for one added slot. For the pending arrival instantiate
t = s and keep by reflexivity. For a returned bank take keep from
BankReturn.keptCursor. The skip path has no root bump and continues
to use the existing Progress.trans and the spent inequality in
Visiting.find. This avoids assuming that a skip leaves deeper slots
or counters unchanged.

For completeness put D = spent + 12332 k. Across a successful root
arrival and return, pre-insertion work n satisfies spent_before + n ≤
spent_hit + 53. The preceding lemma identifies both pending and
returned spent as spent_hit + 800. Hence

    D_before + n + 12374 + 705 ≤ D_return.

The coefficient 705 equals 12332 + 800 − 53 − 12374. Across a
zero-extra skip the index stays fixed and the spent inequality pays
the skip duration. Adding these inequalities cancels all intermediate
D values and yields 705 times the number of completed root steps in
slack. On the last pending hit use RootHit.limit and k < 24500 to
justify subtraction in Nat. No credit is claimed for an early exit
without the requisite hit. The 705 measures instruction slack and does not change μG.
The refactor leaves both the budget and security bound unchanged.
