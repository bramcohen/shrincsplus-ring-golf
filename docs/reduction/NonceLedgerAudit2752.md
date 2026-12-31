# Revised joint accounting after the ledger correction

This supersedes the incremental source amount and selection in
NonceLoadAudit at 7325eba6b. The proof of the interface there
is unchanged. Use the amended ReaderLoadCut at 080ae0e8d. The
initial review missed unqualified flexible applications at
RaisedLedger line 34 and Remaining line 36. For example retaining
FinalBudget.two_loads would still call ClosedHigh.screenedFits.
Drop the extra mixed and whole consumers specified in the correction.
Do not drop the generic screen or unrelated replayFits results.

## Source

Use the post-window 883839 B base of GateVerdict at b4d3d88a2.
My initial 203747 B increment used the larger raw total 887283 B.
The joint increment over SS16 is **200303 B** after the 65536 B
reserve and the 618000 B previous credit. No amount below is added
to that source projection.

I expanded the 124 whole names and 20 mixed names in S. The 18
whole names outside the Load prefix have 41673 raw projected B.
On the original cae8a714ff sources split each mixed file into lines
retaining LF. Sum the listed ranges inclusively after replacing
FinalBudget by lines 36 through 54. The result is 27072 B. Applying
these ranges as written to a generated package is unsafe. After
subtracting the listed redirect deltas from S, RaisedLedger,
Remaining, Limited and RetainedLedger exceed the corresponding
original file lengths by 15, 75, 90 and 45 B. Select declarations
on the original sources before rewiring as instructed, then check
the result in the actual package. The remaining sixteen have the
expected length, which alone does not imply identity.

## Time sensitivity

LC18 is an optional refinement of LC, 0 μG, no further source
credit, medium risk. Intersect the additional eighteen whole names
with the original observed.tsv of NonceRestGate. All except
Uniform2754TightLedger have positive observations above 5.76 s.
These seventeen have 165.49 CPU s in total. Subtract 17 × 5.76
to get **67.57 CPU s** in body savings. TightLedger removes one
unpriced file. Count nothing for partial file edits.

At 738 launches the revised room for Product and all omissions is

    31111.4047575 + 67.57 − 7372r = 31178.9747575 − 7372r.

If 8847 − 124 files actually fit in 727 bundles of at most twelve,
add another 63.36 s for eleven fewer launches. This replaces the
51.84 s sensitivity for 106 deletions. Even at r = 0 and with the
smaller launch count, corrected optimistic Product at 34769 s
overspends by 3526.67 CPU s rounded upward. This does not include
any new redesign or extra proof charges. It assumes all 124 files
can be removed without forwarding files or duplicated prerequisites.
Require the retained supplier and closed-root queue checks before
crediting it.
