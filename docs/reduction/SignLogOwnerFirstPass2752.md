# Owner first-pass execution at 2,752

## Approach

Use the order of the remaining packets as the induction variable.
At an offer the actual packet reply must equal the current element's
answer. Keep the carry, refusal count and number of offers alongside
the stopped prefix. The owner screen can be vetoed by twins, so
require absence of a veto at a winning first-pass callback.

## Estimate

The owner offer takes 22 steps to submit, 17 to pack and one HASH.
Decoding takes at most 12,200 further steps and the return at most 25.
Thus 1,150,000 offers cost at most 14,104,750,000 interpreter steps.
Even with 700,000,000 other steps and an 84,845-step typed return
this is below 67,017,582,400. This allowance is for the isolated
owner program. The physical signer uses a separate paid bound.

## Proof

Write r for the refusal count and m for the remaining offer slots.
Assume the pure list wins with budget 14−r. The head callback's
status is either one or zero by the owner gate. In the first case
the no-veto condition gives a selected return. The typed pack path
then reaches a successful halt. In the second case the suffix is
nonempty and still wins with the updated budget. Since the list
fits in m, the debit cannot use the last slot. The only possible
exit is a resume. Use the updated refusal word and slot count for
the inductive call. Concatenate the stopped prefixes, retaining the
same hash and exact header answer. An empty list cannot win.

Therefore a missing output from the isolated owner program implies
a loss on the ordered packets, conditional on the physical traversal,
the callback steps and the data needed to type a selected return.

### Entry through HASH

The three owner copies share words 0 through 21, while the patched
branch at word 35 occurs only after the reply. Check the initial
two instructions separately. A positive count puts the next fetch
at word 2. The next 20 instructions end with an indirect call, so
the fetch check needs no successor for the last instruction. The
existing register proof supplies the destination 0x20ec. Check the
17 packet stores and setup instructions by the same method. The
endpoint 0x2130 lies outside the owner exit windows, so all 39 steps
form a stopped prefix. The ECALL there reads the original packet and
returns the specified hash at 0x2134.

### Return through the patched test

At word 35 the branch offset changes from 84 to 80. Status four
would therefore reach the zero-return instruction at word 55.
Require a winning list before invoking the ordinary return lemma.
The gate then implies status zero or one. The 13 restored words give
x9 = x10 − 4, so both offsets fall through to word 36. Reuse the
old path only after checking this branch. The remaining paths have
at most ten instructions after the status dispatch. For a resume
check the last jump separately, since the second pass skips it.
For selection check the one or two twin tests followed by the
eight child and return instructions.

### Decoder and screen

Use the saved link and frame from the packet reply. On a draw miss
the carry test and return cost at most 73 cycles. Otherwise search
the same split table, visiting at most 435 unsuccessful rows at
20 cycles each and one successful row. Apply the existing division
and half-decoder specifications at the installed code addresses.
The output consists of 21 digits. Screening scans them and checks
the nine rows in at most 353 cycles. Thus the callback after HASH
costs at most 3,147 + 20 × 435 + 353 = 12,200 cycles. Each step
costs at least one cycle.

Use the original table, digit, and saved-register predicates. Verify
each straight-line instruction slice on the capped image. Replay the
three-way comparisons with the common branch words. For the screen,
instantiate the image-independent row theorem at the capped address.
The resulting PC is the tree's word 22, outside the owner exit
windows, so the body is a stopped prefix as well.

### Normalized selected return

At an isolated offer the earlier upper-layer path need not exist.
Read the stored path slots and sibling values instead. The low two
salt words reconstruct an integer below 2^92 and the third word
is zero. The normalized buffers zero every triple from 69 through
143, including the two high nonce words. The radices there are
positive. Thus among the fixed triples only the guard and indices
4 through 47 require bounds from the ring. Indices 2, 3, 48 through
68 and 138 use the opening data. The resulting bounds apply to
every reply, so they can be established before submitting the offer.

### Reusing the initial ring bounds

At seek retain the normalized buffers, the header and the bounds
on the guard and ring marks. The menu frame preserves all three.
An ordinary callback changes the refusal word, save area, HASH
scratch, output digits and packet position. Each of these lies
outside the retained inputs. Thus resume carries the same bounds
to the next offer. The heap witness only needs to show the chosen
links, opening and sibling properties for successful selections.

### Total local behavior

For an arbitrary packet there are two alternatives. On status four
the reload takes thirteen instructions, the branch takes one and the
zero-return sequence takes three. This returns zero at the tree link
within 12,257 steps of entry. The other two statuses give the ordinary
callback postcondition within 12,265 steps. This distinction permits
a total local execution statement without assigning an impossible
status-four return to the patched image.

### Heap interface

For the heap's extra predicate require the normalized context and,
conditionally on status one, the selection fields. The selected
return equation implies status one. The pair witness supplies
validity, and the stored-path argument supplies the typed result.
Alternatively, with the context available at seek, ask only for the
frame from the traversal to each pair and the conditional selection
fields. The frame transports the context to the pair, and the
callback transports it to the next seek. The heap order itself
remains an input in either formulation.
