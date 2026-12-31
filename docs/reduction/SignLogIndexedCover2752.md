# Indexed failure cover at 2,752

## Approach

Fix a hash, the successful root pair and its mark. Follow the physical
driver only when its semantic run issues. Retain the exact list of
failures in each scan state. An existential history would lose the
connection to the next selection. Use the same hash and visit program
on every edge.

## Estimate

Write N = 2^25, K = 15 and D = 2^21. Allow 4,416,150,000 interpreter
steps to the first scan, 471 per scan and 2,839,000,000 per payment.
The two independent maxima cost 62,805,287,472 steps, below the
67,017,582,400 cycle plan. This bound concerns interpreter fuel only.
The cycle argument still uses the sloping limit.

## Proof

Start the scan with i = j = 0 and the empty list. The final 33 steps
of the first resume deliver that exact history. At an active cut,
j < K and i + D j < N. The scan consumes salt index i. A direct miss
increments x25 and tests the limit. A history miss restores the
registers before the same test. Both preserve the exact list.
The selected edge keeps the paying state and the same place. The
12 preparatory steps, one hash, at most 61 routing steps, jump, at
most 314 history steps and seven restoration steps fit the scan bound.

On a paid issue require a successful exit including HALT. On the first
failure retain its stage f. Write the log with the current list, then
follow the slot test and resume with list (p,f)::fs. The write takes
at most 13 steps and the remaining path at most 37. Only require
a link to a further scan for active successors. The successful semantic
path excludes all other successors.

Induct on N−i. Reserve 471 (N−i) + 2839000000 (K−j) steps. Each skip
uses one scan allowance. Each failed payment consumes one scan and
one payment allowance. On issue those same two allowances suffice.
Compose with the initial link and use the output failure equivalence
to contradict a missing signature. The interpreter step links are
needed in addition to cycle bounds because closed segments can fail.

## Lower comparison

At the HT2 request the existing saved counters use n = N−(i+1)
and k = 26−(j+1). These parameters encode the stored index and
payment count. The active predicate still caps payments at 15.
The request preserves the bitmap, log, saved words and authentication
path. A failure prefix preserves those fields and the coordinates for
all four stage selectors. Require the count table at the reached
failure site separately. The prefix inequality includes 45 steps, so
add five to the launch and comparison budgets for the 50-step exit.

For a successful visit use the comparison's successful execution,
including its final halt. For a failed visit take the first failed
stage of the same comparison. For a counted search, the request span
provides its physical prefix and report. The separate semantic
obligations are equality of the requested target, coverage of the
chosen calls by the base calls, and the return tag on each branch.

## Interpreter steps per offer

Charging 12,244 steps per offer would cost over 13 billion steps
per lower layer. Instead charge 207 steps per offer plus the existing
65,536 reserve on a draw. The entering prefix takes 40 steps, including
one hash. Both the ordinary body and return have steps bounded by
cycles. Thus the ordinary allowance of 206 plus the draw reserve
covers all but the hash. Short exits take at most five steps.

Induct on the remaining offer count with the same reserve as the
cycle proof. A continuation consumes one slot and its draw bonus
equals the change in reserve. A terminal offer needs at most the
remaining reserve. This gives a stopped prefix within the sum of
the row's block and ordinary allowances before the handoff. The
builder uses the same sum since a hash has at least one block.

Round the HT2, HT1 and HT0 report limits to 721, 698 and 674 million
steps respectively, including at most 684 × 9 + 682 after the report.
Allow 700 million for a paired owner stop. Handoffs of 567, 346 and
359 steps and the 45 already included for a retry give a total below
2,794 million. A launch of up to 44 million and the five additional
steps fit in 2,839 million. These are interpreter allowances, with
the paired owner stop and the launch as separate hypotheses.

## Startup and root

Stop at the earlier of the boot and scan addresses. Require the boot
address, the two zero counters, saved input and path, the empty bitmap
and log, the count table and the stored tokens of the root pair. The
boot-only stopped interpreter then agrees in state and step count.
The 33-step suffix to the scan makes no calls, so common calls on
the earlier prefix suffice for the startup used by the comparison.
Read the mark from the stored root tokens. The stopped indicator is
one for every successful root and missing output, which is the
premise of the capped actual cover constructor.

## Selected launch

The capped guard affects the next scan, leaving the paying decoder
and HT3 walk unchanged. At index i the copied x25 gives the salt
for n = N−(i+1). The decoder saves i+1 and j+1, with j < 15,
and reaches the tree in 310 steps. The saved path supplies the
children and table for at most 5,523 further steps. Count cells
lie between 0x10000 and 0x40000, disjoint from writes by both parts.
Retain the actual decoder state for the lower request. This yields
5,833 interpreter steps and 6,058 ordinary cycles from the payment.

## Owner buffers at the first scan

Carry the equality of memory with the loaded input on
`[0x70010,0x710e0)` as an explicit premise at the boot stop. This
covers the salt pad and the buffer interval beginning at 0x70678.
The only possible writes in the 33-step suffix are in
`[4096,4160)`. Thus the whole interval, the seed words at 16 and 24
and the high table starting at 0xff6000 pass to the first scan
without additional steps. The boot frame already supplies the last
two equalities. The copy, token, count, narrowing and seed frames preserve
the interval successively. Their respective upper write bounds are
0x56700, 5040, 0x40000, 163440 and 0x18f0, all below 0x70010.
This reduces the interval premise to the top return, given these
frames for the states of the actual boot prefix.

Use the original signer's payload for load lemmas. The instruction
list is irrelevant to initial memory. At payment, take the high
table and seed words from the indexed scan and the answer from its
physical call at index i. The two remaining loop counters in the ring
request only parameterize the saved frame.
