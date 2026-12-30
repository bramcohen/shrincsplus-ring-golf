# Decoding retained half and quarter fills

Use the actual header H and states a,s of History. At a quarter sector
t ≥ 2 use quarterFill a H o ((t−2)/2) ((t−2)%2) i. At a half sector
t < 2 use halfFill s H o t ptr with ptr the retained half address.
For the half rank use the two child nonces in order, via Width.unpack,
rather than assuming the slot number is the pair rank. A live half is
admitted at rank i only when both child pointers equal the two quarter
addresses with nonces Width.coord i false and Width.coord i true.
History alone gives only existential nonces. The pointer test is
necessary. Equivalently one can enumerate by testing every rank against
the physical links. If two retained halves pass the same test their
input words agree by substitution, so the choice of representative
does not affect the trajectory. Coverage of selected pointers requires
a separate width and link proof.

For p, o, t, i in Count use the following bridge.

```lean
theorem halfRank (h : t.val < 2) (tag : Chain.Header p H)
    (each : ∀ b, QuarterAt zeros (branchCell o h i b) (child b))
    (left : (halfFill s H o.val ⟨t.val,h⟩ ptr).left = (child false).node q 0)
    (right : (halfFill s H o.val ⟨t.val,h⟩ ptr).right = (child true).node q 0) :
    AtRank q zeros o t i (halfFill s H o.val ⟨t.val,h⟩ ptr)
```

The header is 256 times Packets.pos plus 231. Expand the three
nested radices of Physical.packed to obtain the same position.
The half base is 256 + (2o+t) times 16384, and the nonce is zero.
These prove AtSite and the nonce clause. Use the two child fills as
the witnesses of AtRank. For actual pointers the last two equations
follow by rewriting the child addresses and applying History.quarterStored
to the two live children. At a quarter sector the base is
256 + (4o+t−2) times 16384 + 2^26, by division with remainder by two.
The quarter nonce is i. The remaining fields are the physical zero
operands and the high word bound, supplied separately. Thus both
cases give AtRank without assuming label injectivity or counting
arbitrary unused cache words as live.
