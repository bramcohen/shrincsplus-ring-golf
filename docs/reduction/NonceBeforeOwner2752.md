# Row copies before the first owner callback

Transcription of ReaderPhysicalRows2752 at bb74e07c2, through the
first target. With Count, Installed and the signer scan open,
the conclusion in A5 is

~~~lean
theorem beforeOwner {x : Paid} {a : MachineState} (rows : OrdinaryRows x a) :
    ∀ i, i < 8 * 2^(height x.p).value.toNat →
      ordinaryNode a (Row2.dst .labels i) =
        rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h) 2 i
~~~

Use AllRows with depth d and header H in place of the accepted
digest. Carry the equations for the header at 4096, pad at 4112
and degree at j below 45 at the metadata state. Frame preserves
the two words and degree. The ordinary saved slot is item and its
fifth byte is the cap byte by read_digits. Ring parameters give
the cap, below 256 case by case. At 45 the degree is fixed to 35.
The header is the position shifted eight bits and combined with
231. The position bound excludes wrapping and the shift leaves
the low byte clear. Apply physicalHeader, then portRead with
portKey and the two metadata words, seedClose at 45 and parentClose
below 45 as in signerRows.

Let AllAt d N j s assert label equality throughout width d j.
Induct on the logged descent from k with k ≤ 44, the frame from
metadata, input for k+1 and AllAt at k+2 whenever k+2 ≤ 45.
At zero the latter gives row two. At a turn j, obtain Line.cells
from input.setup, pad and the degree bound. For each in-range
column move through the final memory equation. At 45 use fresh
and compose its port frame with the first memory equality and the
metadata frame. Otherwise use parent, move both labels through
the first memory equality and apply the preceding AllAt at both
childFits indices. To recurse move the two input fields through
row.frame and use the bounds radix. The initial conditional
premise at 46 is impossible.

Open rows.logged and start at 44. For i below eight times the
owner count, last.hi gives i below 2049, and the other width
bound follows by expanding the power at d+2+1. Compose copiedLabel
with the resulting AllAt. For snapshot use, rewrite the owner count
by numOwners, then apply Snapshot.ofCopies and physicalRowZeros.
