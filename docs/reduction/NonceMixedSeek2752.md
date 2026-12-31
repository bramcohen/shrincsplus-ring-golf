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
