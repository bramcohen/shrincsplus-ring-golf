# Separate bank obligations of the two owner executions

## Failure

To supply the RetryBanks §5 conclusion, replace countFrame in the
failure alternative of pairBudget and pairedCounted by the conjunction

    countFrame s u ∧ Retained.Kept s u

where u is the physical retry cut. Composition uses countTrans and
Kept.trans. For prepending at the first seek, take Kept.of_frame on
the high-memory equality from tracedSearch. The omitted final 0, 4
or 9 instructions in ownerCut preserve every word by reduction in the
three cases of cutAt. Add this projection alongside countFrame. The
TopBank at the ring thus moves through the physical cut to precisely
the haltRun endpoint by the same Issue.owner_result equation used
for counts. The success case has no retry obligation.

## Selection

The isolated owner reads its own mark bank. It starts at startup,
followed by pay, decode and install. It has no intervening selected
HT0 build. Using a common mark value on the two sides would be too
strong. Even on two states agreeing on every field of Prepared,
changing the word at 0x800010 from zero to 2 changes the first
alternative to a value at least 2^129. Prepared alone cannot justify
the isolated Opening.choices. This example concerns the local
contract, not the actual startup run.

Use an independent premise on the producer

    ∀ x : Paid, nextBank .ht0 x.v

or prove the stronger zero interval for startup,

    ∀ q : Word, 0x800000 ≤ q.toNat → q.toNat < 0x800000 + 24*1134 →
      x.v.getMem q = 0.

These 1134 triples fit by 54*20+53 = 1133. The first word and both
offsets 8 and 16 then reduce to zero. For the interval through startup
use initialState_sign_getMem_zero and retain frame on this interval
alongside the split-bank proof. The coarser HT3 bound 0x830000 would
not suffice. In HT3.Launch.Group.Lazy the actual base 824 is 0x4d7210,
by summing 72 times the capacities 2*7183, 4*1492, 8*543, 16*263,
32*180, 64*144, 78*140, 50*14, 156*13, 412*5, starting at 0xc0000.
The tree records must use this tighter bound. Split HT3 mark writes
start at 0x830000. The remaining boot writes need their own frames.
The isolated owner setup writes salt, answer, profile and low slots
only. Use the same two-sided ExtraFrame already proved through rows,
copy, menu and installation. Keep nextBank .ht0 separately on each side
through traversal. At the selected tips the change to x17 leaves
memory unchanged. Instantiate j and d directly with the given Fin
values, obtaining the choices projection of HeadTrail.Opening on each
side. Neither equality of winning marks nor equality of packed
signatures is needed for the pair of Typed conclusions.
