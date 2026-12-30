# Owner model packet embedding

Continue SignLogOwnerModel2752 in the same namespace. We first map
the port sums into the following disjoint set of physical packet
arguments. Use Wire = Uniform2754.Calls.Wire, Keys.pos of the selected
place p, LogRows.Header and LogRows.drawSplit.

```lean
inductive Atom where
  | ring (row : Fin 2) (site : Fin 256) (degree : Fin 8) (nonce : Fin 5)
      (x y : Endpoint)
  | tip (owner : Fin 64) (x y : Endpoint)
  | merge (height : Fin 5) (index : Fin 32) (x y : Label)

def Atom.cell {D : Finset Query} {p : Digest.Place} {b c : ℕ}
    (h : Header D 0 p b c) (one : ∀ q : Query, q.1 = 0 → q ∈ D) :
    Atom ↪ (drawSplit h.draw).N
```

The numeric encodings are Ring.packet at position pos p, Root.packet
at that position and upper on channel merge with widen x and widen y.
Keys.pos_lt gives both the 40 and 48 bit bounds. The three encodings
are injective by Ring.unique, Root.unique and upper_unique, using the
left inverse of widen, and pairwise disjoint by separate, upper_ring
and upper_root. They fit in 512 bits. Therefore the one-block queries
are injective by taking the natural number of their payloads.

Write w and t for the first two unpacked words. They are the low
64 bits and the next 64 bits of this number. Ring has w mod 256 =
231 and w / 256 = pos p. In t the fields t / 256 mod 64 and
t / 2^26 mod 64 are degree + 1 and row. This covers the quarter,
half and unary cases, including nonce zero. Tip has w mod 65536 =
1280 and t mod 2^48 = pos p. Merge has w mod 65536 = 1536 and
t = pos p. In both latter cases the low 16 bits distinguish the
packet from public key merge and repeat. These same low bits
exclude KeyWord. On the ring branch the low byte excludes KeyWord.
None is a framed message or an offer, and classifyWords and placeOf
therefore give row2752 = some (.leaf p) by decoding pos p. Membership
in D follows from one. Every Header.draw query has low byte 4 so all
these coordinates are nondraw. The inclusion back into Query is the
specified packet. Thus for each port, reading the nondraw component
of v equals reading raw u v there, by drawSplit, extend_read and
placement freshness. Its permitted projection also agrees because
this is the right row and not a message.

## Numbering the ports

For the two loaded triples at each quarter site take a fixed function
load : Fin 256 → Endpoint × Endpoint. This choice need not be injective.
It depends only on the fixed inputs, never on v. The target signature is

```lean
def number {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (load : Fin 256 → Endpoint × Endpoint) : Ports u ↪ Atom
```

Quarter at site j uses row 1 and degree 7 with the indicated nonce and
load j. Its seven outer sum components use degrees 6 down to 0 with
nonce zero and second endpoint zero. Half at site j uses row 0 with
the two quarter trees numbered 2j and 2j+1. Its pair site uses degree
7 and nonce zero, then seven unary sites as above. Each menu lies in
the range of one owner o, with quarter sites 4o through 4o+3 and half
sites 2o and 2o+1. Its last pair uses Atom.tip o. Distinguish the
quarter and half sites by row and index, the unary sites by degree,
and each last pair by the tip constructor. Equal inputs at separate
sites cannot alias.

At a subtree with 2^k owners starting at j·2^k each half is numbered
recursively at k−1 and index 2j or 2j+1. The additional pair uses
merge height k−1 and index j. Its index is less than 32 since k≥1
and the whole tree has at most 64 owners. To separate siblings, assign
each atom its first owner, namely site/4 for row 1, site/2 for row 0,
owner on tip and index·2^(height+1) on merge. This lies in the
subtree interval by induction. To separate the parent merge from
descendants use the additional invariant that every merge height in
the subtree is below k. Apply the same interval argument to the two
root children. The root itself contributes no nondraw merge. Thus
number followed by Atom.cell supplies the full fixed embedding.

## Uniform interval invariant for the transcription

Measure left endpoints in quarter sites. At a row-one ring site use
the site index, at a row-zero site twice the index, at tip four times
the owner and at merge index times 2^(height+3). Use ranks 7−degree,
15−degree, 16 and 17+height respectively. This folds the nonce site,
the seven unary extensions and the merge-height induction into one
invariant.

```lean
structure Named (P : Type) (i n rank : ℕ) where
  run : P ↪ Atom
  span : ∀ x, i ≤ (run x).start ∧ (run x).start < i+n
  bound : ∀ x, (run x).rank ≤ rank
```

Two adjacent intervals of equal length and rank concatenate with
doubled length. An injective new site with start i and rank exactly
one greater than the bound extends a nonempty interval without
aliasing any old site. The two operations suffice for number.
The quarter leaf starts at rank 0, a completed quarter ends at 7,
the half pair starts at 8 and ends after the unary steps at 15.
A complete owner tip has length four and rank 16. Joining two
subtrees of length 2^(k+2) and rank 16+k at parent j starts the new
site at j·2^(k+3), exactly the left child start. The right start is
one child length further. Its height field k gives rank 17+k.
