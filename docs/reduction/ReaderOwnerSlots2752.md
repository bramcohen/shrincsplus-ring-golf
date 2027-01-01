# Reading a live owner slot

Use the History established in ReaderOwnerCache2752. For each live
slot read the two triples at offsets 0 and 24 in the current state s.
The claim is that they are the two outputs of a single menu spec
with known header, base, degree, nonce and two known operand triples.
Represent this by Loaded q H B d n s ptr X Y, existentially retaining
the spec input state with loads X and Y at its register pointers.

The second coordinate of a quarter is 5(2i+j)+n with i,j below two
and n below five. A half has coordinate 20+25i+k with k below 25.
The intervals are disjoint. Within each interval the remainder and
quotient give all coordinates uniquely. The first coordinate gives
the owner. Consequently projecting a particular live index through
History.born identifies both the type of birth and all its indices.

* For quarter (o,i,j,n) the operands are the loads at row(o,i,j)
  and row(o,i,j)+32 in the initial left state a. The base is
  serial(o,i,j) and the degree is degree a 1. The historical input
  state is reached by composing KeptCopy with the arm frame. Thus
  MenuData.loads applies with a on the left, using reflexive label
  agreement transported by KeptCopy. The word at 5120 is preserved
  since it is an owner input. The low 32 bits of metadata are n by
  Arm.low, Done.links and slot preservation. Reading them at offset
  48 gives n by quarter_word32 and n < 5.
* For half (o,i,k) there exist l,r below five with both quarter
  (o,i,0,l) and quarter (o,i,1,r) live. The operands are the two
  current root loads of these quarters. The base is parent(o,i),
  the degree is degree a 0 and the nonce is zero. At input the
  registers point to those quarters, memory equals the linked state,
  and both quarters have remained unchanged since that state.
  The two 32-bit pointers packed at offset 48 are preserved from
  Points by Done.links. Reading either with Row.quarter.child gives
  its actual address since both addresses fit in 32 bits.

In both cases Chain.Header identifies the header by its natural value.
The saved Done.root and Done.mark equations are transported to the
current loads by Unchanged.root and Unchanged.mark. This proof uses
only the cells named by the birth, so later allocations of distinct
slots cannot change the result.
