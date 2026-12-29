# Selected owner cycles at 2,752

## Approach

From the selected callback return, transport the ordinary instruction
trace through the shared opening and pack windows. Keep the instruction
cycle charge in every transport step. The count of steps alone is
insufficient for the termination bound.

## Estimate

The dispatch costs 3 cycles. The path uses at most 676 times the height
plus 3, followed by 444 cycles of assembly. The pack body costs at most
79,415. A successful copy and return cost 1,020 and the status test
through halt costs 4. Refusal costs 2 to return and 5 more through the
common rejection. At height 6 this gives at most 84,945 ordinary cycles
and no compression calls.

## Proof

Induct on the reference trace to the status test at 0x74ac. Each
instruction in the opening windows is shared and preserves the allowed
control locations. A transfer into the pack strip continues under the
pack return invariant. An early rejection cannot reach the test. Neither
can an earlier occurrence of the test. Each transported instruction
has the same cost because the decoded instruction is unchanged.

A returned path with 36 records and readable opening data reaches the
pack call. The pack body either refuses or completes the copy. Both
return to the test because register x1 retains the return address.
A nonzero result takes the three instructions to the success halt.
A zero result jumps to 0x136c and uses the supplied rejection segment.
Both branches terminate within the estimate without a validity
assumption on the packed fields.

## Composition from the ring entry

### Approach

At 0x69cc split the owner row into the ring, menu, search and exit.
Capture the incoming paid witness in the intermediate predicates.
A search exit either reaches an actual selected return or enters
an owner failure handler. A callback refusal that continues searching
is still part of the search.

### Estimate

Using section 4 of Uniform2754WorkerThreeLogTermination2752, count
807,293 ring blocks, 49 per menu invocation for 13,504 invocations,
and twice 63,620 plus 1,150,000 for search. The respective ordinary
allowances are 45,051,910, 2,630 per menu invocation, and

    11 (173287348 - 12250²) + 2560 × 24500 + 764 × 63620 + 206 × 1150000.

Reserve 4,000,000 ordinary cycles for both possible exits. This covers
the selected return with 3,915,055 cycles to spare. In total the row
uses at most 2,746,229 blocks and 688,266,438 ordinary cycles.

### Proof

Bind segments at the two intermediate predicates, then split on the
search outcome. A selected return closes with the instruction bound
above, which can have any postcondition. A failure uses its supplied
continuation to the common cut. The two exits are alternatives, so the
larger allowance suffices. This conditional composition leaves the
three preceding segment bounds and the handler proof to their callers.
