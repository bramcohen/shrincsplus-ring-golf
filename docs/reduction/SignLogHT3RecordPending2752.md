# Frame two pending records at 2752

## Approach

Combine the live bank with the same decreasing rank and cursor credit used in SlotPending.

## Estimate of the truth

The record slot ends at or below the next band for every index below 7183. No additional scan is charged.

## Math for the proof

For a closed row, move the bank unchanged to the final batch. Otherwise prepare the child cursors and split the row result. An advance keeps the bank. A request uses both selected child memberships and the free slot to extend the links. The frame three batch supplies the starting frame two bank.
