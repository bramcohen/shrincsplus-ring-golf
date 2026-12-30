# Live record links through one HT3 batch

## Approach

Use the link history of HT3LoopBatchLinks2752 to transfer membership
in the two child lists. Measure membership in the full record area,
separately from membership in the filtered pointer array.

## Estimate

A batch with r original records and b fresh requests leaves r + b
records. Its output array contains at most the frame capacity in
pointers. No extra execution or label assumption is required.

## Proof

For an old link, consult the original record invariant. For a newly
constructed link, both halves are copied from the two child arrays.
Their entries are 32-bit values so truncation and zero extension
recover the pointers. The child lists keep their two endpoints.
The located field of the link history puts every survivor in the
full output record area. The array lookup argument follows
HT3FinalLists2752. List membership is from SignLogHT3WalkRecords2752
on bramcohen/opus-g1-ht3start.
