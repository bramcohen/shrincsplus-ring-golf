# Local startup obligation at the HT3 entry

This estimate applies to the image before the termination cap, at
`65b842e45d25b5eabb3d9e939bbb1143a5835860`. The check also compares
the installed image. Of these 208 words, 207 still agree. At `0x11d8`
the old `0x02000d37` became `0x1fd021ef`, a call to the limit helper.
For the installed suffix use [the capped startup check](SignLogCapBoot2752.md).
The step estimate below does not cover that call.

## Approach

Use the actual first four instructions to enter the tree at 0x5808,
then a stopped execution through its return at 0x1010. Reuse the
saved-path proof from SignLogBootSelected2752 after the successful
branch. The normalized launch is evaluated on the same hash.

## Estimate

The loader call costs four instructions and the branch one.
The selected suffix needs at most 55507 instructions. Thus the
overhead outside the stopped tree is at most 55512. The example
startup budget of 2^30 leaves 1073686312 instructions for the tree.

Run `python3 -I -B docs/reduction/scripts/SignLogBootTop2752.py`
to check the arithmetic and the 208 unchanged instruction words
used by these startup windows.

## Proof

The initial state is identical to the earlier image's loaded state
because the payload and inputs are unchanged. The four actual
instructions establish the ordinary Invocation predicate. The
stopped link for HT3 can be composed with this call and the
nonzero-return branch. The Chosen frame at that return suffices
for the copied records and count setup, with one extra preserved
word for the failure log. Use selected_gaveUp for the remaining
instructions. The stopped run requires a successful return and
the frame at the actual top pair. These do not follow merely from
the numeric step bound.

## Lean

SignLogBootTop2752 reduces ActualCover to the stopped top obligation,
common launch calls and lower progress.
