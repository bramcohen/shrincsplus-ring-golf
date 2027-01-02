# One owner walk for the paired search and the resource bound

## Approach

The [three-consumer cut](SignerConsumerCuts2752.md) leaves a choice about
the signer walk. Keep the current termination proof and see how much of
the completeness proof can reuse it. At a first seek, strengthen the
physical walk with an optional second state for the isolated model.
The physical proof still needs to work when no model is supplied.

## Estimate

The following measurements continue the second output line of
[signer_consumer_cuts.py](scripts/signer_consumer_cuts.py) after the
BootOccupied row, using the same control, method and nine keep roots.
Write I for blocking SignLogA5Induction2752, R for blocking
SignLogRetainedPayment2752, and W for blocking Uniform2752CertificateOwnerWalk.

| Blocked | Restored SignLog module | Measured modules | Measured R4 bytes |
| --- | --- | ---: | ---: |
| I | none | 32 | 116,985 |
| R | none | 57 | 218,824 |
| I R | none | 171 | 713,348 |
| I R W | none | 236 | 1,042,960 |
| I | A5BucketExit2752 | 21 | 78,363 |
| I R | A5BucketExit2752 | 78 | 297,187 |
| I | A5States2752 | 10 | 38,282 |
| I R | A5States2752 | 67 | 257,106 |
| I | RetainedRefusal2752 | 32 | 116,985 |
| I R | RetainedRefusal2752 | 33 | 121,675 |

The realistic starting point preserves RetainedPayment and the definition
of SuccessAt in A5BucketExit. At the RT-14 ratio 47,633,289 / 59,442,634
that exposes an estimated 62,795 packed bytes gross. Retaining A5States
leaves an estimated 30,677. Even the broader I R scenario falls to an
estimated 97,502 when restoring RetainedRefusal. The route overlaps the
earlier O cut. Do not add the figures. Estimated additional price is zero
μG if all existing ceilings hold. Kernel risk is duplicating the physical
edge proofs and reducing new arithmetic once per case. A generic induction
with linearly weighted budgets can put the arithmetic in one place.
Kernel time and memory are unmeasured.

## Worked argument

### Two uses of the hit

SignLogA5PairedBody uses pairedSeeks, which forgets the extra hit witness
from pairedSeeksHit. In contrast SignLogRetainedSearch uses pairedSeeksHit
itself. Its Live.Hit.selected uses the kept head and written table to
produce CapIssue.SelectedAt. Thus a useful common target at the two first
seeks a,b is exactly

    pairBudgetFor (SuccessAt x a b) x.h x.p a b
      666311421 (CYCLE_LIMIT − 33688580).

Here x is the actual paid step. The hypotheses are Front, OrdinaryRows,
Launch and nextBank as in SignLogA5Induction. The left prefix starts at
the physical first seek. The right prefix starts at the isolated first
seek. The right side must be good, including the permitted ordered query
trace at the leaf address. Both use ownerStop. In the successful case
require SuccessAt on the left and Typed on the right. In the retry case
require both owner RetryCuts and the physical stack, LowerFrame,
countFrame and Kept clauses of pairBudgetFor.

### A sufficient induction with exact integer allowances

Use the physical OwnerWalk.Budget from SignLogCapWalkBudget. For a budget
B put F(B) = B.blocks + B.ordinary. Define the following step allowances,
separate from the physical resource bounds.

    L(B) = F(B) + 33 B.offers
    R(B) = 109 F(B).

The physical allowance counts instructions for the paired proof. It
does not raise the physical ordinary allowance. The model may use many
more instructions. The table uses the exact equations of prices and the
1,150,000 initial offers from budget. Both slack columns reserve 84,845
instructions for the ending.

| Height | Blocks | Ordinary | F | 666,311,421 − 84,845 − L | 2^36 − 33,688,580 − 84,845 − R |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 1,678,004 | 623,781,480 | 625,459,484 | 2,817,092 | 510,619,555 |
| 5 | 1,627,284 | 604,194,552 | 605,821,836 | 22,454,740 | 2,651,123,187 |
| 6 | 1,861,812 | 625,627,352 | 627,489,164 | 787,412 | 289,384,435 |

These particular coefficients are the largest integer coefficients of
the displayed forms valid at every height. At height six another unit
costs 1,150,000 on the left or 627,489,164 on the right, each exceeding
the corresponding slack.

For a chosen initial pair a,b suppose a relation at budget B and states
s,t carries the needed physical and model facts. Require the following
two alternatives for every related pair.

1. Finish at s,t with the success or retry facts above. For the physical
   projection also require OwnerStart.Returned at s. The success case
   projects from Typed by Typed.selected_return. On retry, membership
   in RetryCut alone does not establish the physical return condition.
2. Give a positive ticket cost C, Spend B C D and a related successor
   u,v at D. Supply the physical FixedSegment to u with costs C.blocks
   and C.ordinary, a physical Prefix to u of length at most L(C) and a
   good model prefix to v of length at most R(C). Preserve LowerFrame,
   countFrame and Kept from s to u. Use equality to u as the physical
   postcondition so that bind uses exactly the indicated successor.

Under these requirements the paired conclusion at s,t has allowances
L(B)+84,845 and R(B)+84,845. Induct on F(B). At a finish take two empty
prefixes, with empty permitted trace on the right. The success suffix
costs 84,845. RetryCut has indices 45, 49 or 54, so the respective
additional costs after subtracting 45 are 0, 4 or 9. The physical frame
facts hold by reflexivity. In the step case Spend.decrease applies.
Spend.blocks and the work and offer inequalities imply

    L(C)+L(D) ≤ L(B),    R(C)+R(D) ≤ R(B).

Apply pairBudgetFor.prepend to the recursive result. The same induction
gives the physical FixedSegment by bind and weakening, using the original
two Spend bounds. No step count is inferred from a closed segment.
The first-seek table now permits weakening to the claimed pairBudgetFor.
The physical front costs at most 33,688,579 steps and the model front
at most 33,688,580 including its jump, exactly as in Front. The left
sum is 700,000,000. The right sum is CYCLE_LIMIT.

### The actual cover and the physical launch

With this target proved, the original use of ownerBodyFromSeeks follows
by forgetting Hit. The stronger successful branch feeds the existing
Launch.ownerSelected. If a model success gives the retry alternative,
ownerCut and owner_result identify its final state with a non-issued
state, contradicting the model result. This is the case split already
implemented in SignLogRetainedSearch.

There is also a direct route from the kept scan to CapActualCover.
For a successful top and Returned, take initialKept in RetainedBankStopped.
It gives the initial ExitLink of length at most 4,416,150,000,
ScanKept with empty history and PaidProgressKept. If stopped is not one,
the Boolean test in Returned.stops gives Issues. Apply issueFuelKept to
tailLoaded, this paid progress, the initial scan and Issues. Compose
with the initial link using reserve_room. Success at CYCLE_LIMIT
contradicts the missing output by run_output_eq_none_iff. This gives
the premise of CapActualCover.ofStopped. In this route selectedKept
and PaidKept.issuePath both start with physicalLaunchGoal and use
launchVisitFrom. For retry, compose the retained memory from the tree
to the old state with the retained memory from the old state to the
failed prefix. This is exactly the use of BankFrom.move in selectedKept.

The kept route is a logical reuse opportunity only. In the original R4
output some kept fuel and retry proofs are absent. Reintroducing those
proofs costs bytes. The argument does not eliminate the physical launch
proof or the actual output proof.

## Gaps and decision

The arithmetic and the conditional induction above do not establish the
local relation. OwnerStart.Walk quantifies over arbitrary Source and
Start. A5 requires an actual Paid, Launch, Front and an isolated program.
A physical start by itself supplies no such model. Keep the unpaired
branch. Conversely FixedSegment.closed permits faults and stops without
a postcondition. Even a returned physical state loses the permitted
model trace, the paired hit, and the retry frames. The two families
also have different intermediate cuts. A proof needs to align them,
possibly grouping several physical tickets before advancing the model.

The first-seek relation, its edge proofs and the physical retry endpoint
alignment remain gaps. The costs above give limited room for those proofs.
I would keep the existing walk and price the shared return at zero net
until there is an explicit local construction fitting that room.
