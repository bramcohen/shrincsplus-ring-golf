# Match the final two block tags without enlarging State

This concerns the proposed instantiation of SourceCheck.other in
Uniform2752InteriorParamCheck at 5efba78c4 with blockSrc in
InteriorBandInputs2752 at 415c12ba0. It does not contradict the
conditional soundness theorem. The hypotheses of the proposed
instantiation are too strong for the current mark.

## A zero column

Take a first band, for instance width 16, q=4, triple true, j=5,
e=4 with previous zero. At b=9 take entering c=0, outgoing h=0,
no arrivals and no compulsory token. This is a no-exit term.
The test in [Core.cell](../../src/Uniform2752InteriorBandCore.lean)
is true even then, because lo=0. The same holds for every cell
and tailCell with lo=0. The fields a,b,t of every gathered entry
are consequently zero by [coreParts and tailParts](../../src/Uniform2752InteriorBandMatrix.lean).
This also holds in block 10.

[EntryFit](../../src/Uniform2752InteriorBandEntryFit.lean) for m=false
therefore gives physical left and right each ≤0 by Fits.left and
Fits.right. History.mark at 5efba78c4 is false for both blocks.
Take a single outgoing transition of weight one from count zero
to count zero on side false. Its sideCost at j=0,m=false is one,
since both count scales are one. Thus PhysicalStep.cost would
require 1≤0. More generally any positive such weight fails, and
by nonnegativity and positive scale no positive transition at
these blocks can satisfy the unmodified ordinary check. A dead
row does not supply a positive path. This is a discrepancy of
the interfaces even before pricing particular paths.

## Repair at boundary 10

Keep History.State, addr, sideBit, flag, goodEnd and terminal.
In Uniform2752InteriorHistoryTrace use the following definitions.

```lean
def mark (b : ℕ) (s x : State) : Prop :=
  if b = 10 then s.2.2.2 = true else x.2.2.2 = true

def admits (x : Desc k q) (c : Case) (b : ℕ) : Bool :=
  if h : b < 9 then
    let lo := lowerLimit selected k q c
    decide (lo = 0 ∨ lo + extra k ⟨b,h⟩ < exits9 x ⟨b,h⟩)
  else if b = 9 then decide (lowerLimit selected k q c = 0)
  else false
```

At b<9 the marker still reads exactly the original destination bit.
In trace_marks rewrite hm and unfold mark, then use b.isLt to
exclude b.val=10 and proceed with the same proof of admits.
The hypotheses of trace_pay concern only the first nine blocks.
At b=9 read the bit written to vertex 10. At b=10 read this same
bit from the source. The bit entering boundary 11 is false by
reduction, so trace_end still applies and no terminal test changes.

For both final blocks let P be previous k q c, definitionally
lowerLimit selected k q c. Here hi=33. At P>0, lo=33 and every
retained exit count is ≤hi, so both cell tests give tag zero.
At P=0 both give tag one. Hence the bit read in both blocks is
exactly the matrix tag. In defining component weights, keep only
destinations with bit (P=0) at b=9, use an inactive row for the
opposite source bit at b=10 and always write false at b=10.
There is only one legal bit assignment at this vertex for fixed
case, and no sum over alternative bits. Earlier local changes have
already expired since j+6≤33. Neither the flag nor the side of
a transition is the mark.

All intermediate addresses ignore this bit. Flipping it at vertex
10 for P=0 is a bijection of supported traces preserving counts,
changes, flags and tuple fibres. The old first nine marks already
include a true one in that case. At P>0 the last two marks remain
false. The terminal guard and the product of transition weights
are unchanged under transport. Thus the repair needs no new entry,
extra states or tick allowance. Only the proof of agreement between
the paid transitions and the installed tags changes. Allow about
1–3 kB of Lean edits, pending validation of the downstream modules.
