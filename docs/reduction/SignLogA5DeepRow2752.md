# Owner partner scan below the root

Take a legal Lazy.Row s j n k with j>1. Prove the installed path to
the first equal tag or exhaustion from either fresh resume at word
18 (k=0, parent link present) or suspended seek at word 0 (the row
has room and the saved cursor equals partner k). In particular k
may equal count n. Let s* be s with x1 set to seek+156. The result
is Lazy.Result h s* t j n k c. Requiring the original x1 in Change
is false. For example, at fresh entry with x1=0 the JAL at word 38
writes seek+156 and no later instruction before word 90 or seek
changes it. Neither Row nor the return entry tests x1. The caller's
return link remains at 0x100000.

## Entry and label

Use Parent.returning for six instructions at 18, transferring the
common slice. At a pending seek use the installed parentJoin.
Even a cursor at END is nonzero by Row.cursor. Thus the live branch
takes tests j+9 instructions to word 24. Both give AtRow relative to
s. The nine instructions starting at 24 see x7=0. Use Shared.range
on the common slice and the displacement and stop equalities from
AtRow.load. The drawing address is the supplier's slot n/2, the end
is partner (count n), and x16 still holds partner k.

Call scan by call_scan, then Scan.deeper. The current frame is
different from the root by j>1, so those three helper instructions
load x21 at drawn+24 and return to word 39. The read is valid by
Row.drawn. Use word_eq_getWord32 to identify the tag. The only
additional clobber is x1. For a register outside TopSeek.scratch
split off x1, where both the result and s* give seek+156. All others
use Kept through the initial range and the helper's actual register
updates. Memory is unchanged. Thus Loaded holds relative to s*.
Row also holds on s* since the pass and root registers and every
memory read are unchanged.

## Suffix induction

Use the common words 39 through 54 with the owner jumps at 47 and
50. Transfer one comparison of four instructions, the matched tail
of five, the exhausted test of one and the increment of four. Each
transfer checks only the indicated length beginning at its own PC.
In particular a long skip is an induction over actual unequal slots,
never an unrolling of all branches in ownerCheck.

After i misses, x16 is the original cursor plus 32i, word 39 is
current and Cursor holds from the loaded state. Prove this by
Shared.compare, preserving x21 and the source memory and adding 32.
If r is the least offset with k+r<count n and equal labels, apply
one last comparison then the matched tail. The low word at j+24
is unchanged, the high word holds partner (k+r+1), and the selected
addresses in x17,x18 have the parity ordering. This costs c=4r+9.
If no such r exists take i=count n-k. The test sees END and reads
no label there. Increment STEP and clear CUR in the same doubleword
for c=4i+5. These are exactly the two constructors of Lazy.Result.
All stores are at framePtr j+24.

Thus fresh entry costs 19+c and suspended entry tests j+22+c.
For two rows, equality of both label streams on the live suffix
suffices to choose the same branch and r, with the same c. Change
preserves the owner region, position, pad and count, so we get a
paired dry OwnerWalk. Inventory and Active transport through the
single change on s* because they do not inspect x1. At the first
return j=h.count/2, n=k=0. The new supplier satisfies availability
by Waiting.fulfilled and menu_update. The opposite prefix is empty,
so the first resumed scan costs 24, makes STEP one and returns to
seek. This row argument excludes j=1, where the indexed helper
uses a different cursor representation.
