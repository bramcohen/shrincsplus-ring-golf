# Initial pair at a mixed launch

Use ReaderPhysicalSynthetic2752 at eac0ad2db and the normalized
start of NonceIsolatedStart2752. In the A5 namespace take

~~~lean
structure LocalSeek (p : Place) (y : ℕ) (b : MachineState) : Prop where
  start : ∃ S, SearchStart (height p) S b
  pos : OfferAt p b
  target : (b.getMem 0x18f0).toNat = y
  fresh : FreshCounters b
  counts : HasCounts b
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) b
  zeros : ∀ i, i < 8 * (height p).count →
    Signer.MenuChain.load b (Row2.dst .labels i) = Signer.MenuChain.zero
~~~

Apply isolatedStart at one fixed input. By cases on height its
count is at most 64. For i below eight times this count, Row2.dst_nat
at offsets 0, 8 and 16 puts all three word starts in the zero
interval of the start theorem. Unfold load and zero. This gives
LocalSeek with High and the cleared word at 5120 separately.

For a physical Front x d w y u s a b₀ and LocalSeek x.p y b,
use the following conclusions.

~~~lean
OfferBase a b
InitialPair (height x.p) a b
Held a b a b
Live.Descriptors (height x.p) x.p a b
~~~

The tag and position in OfferBase follow by equality of toNat
using the two OfferAt records. For target, the left seek saved
0x18f0, which is readTarget at s and hence y. Factor the
ComparedSearch.initial proof at its actual premises, the two
SearchStart proofs and the position word equality. Each installed
proof gives a Ready and a copy of 4320 at 0x2008, so the packet
words agree. Use paired, alike, innerAt and heads_zero exactly
as for ComparedSearch. The position field follows via the copies.
No pair of equivalent initial label banks is used here.

For Held retain the left count table and pad bound of Front.held.
Use the LocalSeek count table and compare number and pad with
the two fresh equations. All other fields are reflexive.
For Descriptors apply firstFixed on each side with the corresponding
headers and OfferAt, use the paired limits and divisors, and
take rootAt from the first search. For the right Vacant use
vacant with the second component of the paired cursors.
Control on the right follows by startControl on the same search.
The mixed traversal must still carry separate load equations
for the two banks.

## Separate banks

The initial pair is not an instance of the old MenuData.
If the physical label at 0x44000 has first word 1 and the
synthetic one is zero, SameLabels fails at i = 0, k = 0.
Use the following replacement from ReaderPhysicalSynthetic2752.

~~~lean
structure MixedData (h : Height) (a b s t : MachineState) : Prop where
  left : SameLabels h.value.toNat a s
  right : SameLabels h.value.toNat b t
  high : Stores.Menu.High s t
  degrees : Stores.Menu.Degrees t
~~~

Initialize at s = a, t = b by reflexivity on each bank, High
from the two loaded tables and degrees from LocalSeek.start.
To move to u,v along two KeptCopy proofs, apply SameLabels.move
to each bank with the identity KeptCopy on its initial side.
Compose the high-word comparisons in the two frames and apply
Degrees.keep at 5120. Factor MenuData.loads at its sole input
SameLabels. At index m = 2*(4*o+2*i+j) and its successor
the bounds o below count, i and j below two give m+1 below
8*count. Expand MenuChain.load at offsets 0,8,16. The three
equations are the corresponding label frame. Thus the left
loads equal the original left loads. The right loads equal
the originals on the right and hence zero by LocalSeek.zeros.
The labels on opposite sides are never equated.

Uniform2752NonceMixedData implements initialization and transport.
Its imageWord lemma uses the high-memory argument of ReaderPhysicalAcross2752
at 62e02bb5d on each sign input. It preserves the data image when removing
the two input writes, so the synthetic input can be fixed independently
of the physical record. MixedData.loads extracts both ordered operands from each bank. The traversal remains separate.
