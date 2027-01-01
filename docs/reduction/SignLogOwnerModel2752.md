# Owner RootModel on the nondraw coordinates

This is the owner instance for SignLogInstalledRows2752. It also gives a
single construction of the stopped row for the old offer prefix. Fix the
place, the exterior, and the installation data that determine the queries
before looking at the contents of the row. The packet input below is a
family of embeddings into Q = (drawSplit h.draw).N. It is not an injection
of the infinite type Query into a finite domain.

## Why the pointwise construction needs an extension

In SignLogCapChildPhysicalTree2752 the tree uses a tip embedding that
depends on the hash, and the result assumes TipUnique. Neither a single
such tree nor a family chosen after seeing the answers suffices for the
uniform estimate. For instance, set every menu reply to zero. Both halves
of every tip at the first owner are then zero, so indices 0 and 1 give
the same tip packet. Both exist even at the smallest tip capacity, 211.
There is no unconditional TipUnique. The all-zero example already
stops at a repeated quarter response in the construction below.

## Fixed construction

Use the following shape for each of the two child subtrees. A join
specifies matched bits, old threshold, physical capacity and the common
shape of the children. A step is one complete unary level. The labels of
a node may differ from those of its children after an injective change
on the decoder image. In particular a menu endpoint needs 129 bits.
A global injection of all 129-bit values into 128 bits is unnecessary.

```lean
inductive Shape where
  | leaf (n : ℕ)
  | step (s : Shape)
  | join (bits old cap : ℕ) (s : Shape)

def chain (s : Shape) := Shape.step (.step (.step (.step (.step (.step (.step s))))))

def ownerSide (u : ℕ) : Shape :=
  let quarter := chain (.leaf 5)
  let h := if u = 16 then 25 else if u = 32 then 17 else 15
  let half := chain (.join 0 h h quarter)
  let tip := if u = 16 then 616 else if u = 32 then 274 else 211
  let leaf := Shape.join 0 tip tip half
  let low := if u = 16 then leaf else if u = 32 then .join 8 162 162 leaf
    else .join 4 162 162 (.join 8 77 77 leaf)
  .join 9 9667 12250 (.join 9 2319 2640 (.join (if u = 16 then 8 else 4) 1183 1250 low))
```

Make two children with this shape and disjoint regions. In the
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel the exact
inductive invariant and final estimate are as follows. Define old
and cap to be n on leaf, inherited on step and the indicated fields
on join. Slots are n, child slots plus child cap, and twice the child
slots plus cap respectively. The old profile is empty on leaf,
unchanged on step, and prepends (bits, child.old) on join. The extra
profile is empty on leaf and unchanged on step. On join it is empty
when old = cap, otherwise prepend (bits, child.cap) to the child's
extra profile.

```lean
structure Fits {Q V : Type} (M : TreeModel Q V) (s : Shape) : Prop where
  slots : M.T = s.slots
  old : M.oldCap = s.old
  cap : M.newCap = s.cap
  base : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.old s.base (fun ω : Fin N → Ans => M.oldShort (ω ∘ e))
  extra : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.cap s.extra (fun ω : Fin N → Ans =>
      ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap)

theorem events {Q V : Type} [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (left : Fits M.left (ownerSide u)) (right : Fits M.right (ownerSide u)) :
    CapEvents 0 M.rootOf M.ovfOf
```

The induction is over the actual TreeModel constructors, with a
separate packet embedding at each occurrence. At a leaf use singleTip.
Old shortage is false and a successful list is full by slot_spec. At
a step apply unaryStep. Its old event is exactly the child event on
the left injection composed with e. All steps here have equal old and
new capacities and empty extra profile, so slot_spec handles extra.
At a join take joinNode, using the disjoint child regions and a packet
embedding disjoint from their union. Match equality on the specified
low bits of decoded slots. Use joinNode_oldShort_owner with m = child.old
and both induction hypotheses at the two composed embeddings. This
works also for zero bits by subsingleton equality in Fin 1. For extra
at a growing node use joinNode_extraShort_owner with m = child.cap
and n_out = cap. Otherwise use the lower bound of slot_spec and
Owner.empty. This explains why the extra profile ends immediately
below the 1250 level, even though that subtree can still stop early
for an old shortage. An unsuccessful result is never a witness to
this extra event.

For recoding by f on output values, require g (f (M.outDec a)) =
M.outDec a for every reply a. Map both optional lists by List.map f
and use f after outDec. Every successful slot entry lies in that image
by slot_entry. Thus g recovers all entries and the mapped list is
duplicate free. The slot indices, schedule, regions, caps, repeats and
old event do not change. Mapping commutes with coupled_eq, and a mapped
optional list is absent exactly on original absence. Successful short
lists pull back with unchanged length. The reverse implication follows
by mapping the witness. At the tip join use the wide inclusion of the
120-bit-residue label decoder into 129 bits, then project to the original
128-bit label. The wide inclusion is a left inverse on this image.

The two children have old profile (profile u).tail, extra profile
(extraOwner u).tail, old threshold 9667 and capacity 12250. Slot counts
for both sides combined are 63876, 70244 and 89220. Indeed charge eight
calls at each of the 4u·5 quarter and 2u·h half positions plus one per
physical nonroot heap entry. Even the square of the largest slot count
is below 2^40. Bound allRepPairs by the cardinality of the whole product
and use RootModel.capEvents_owner. Its four proof inputs are the two
Fits projections at eL and eR. This does not condition the bucket
estimate on reaching a request.

## Named packet and execution inputs

Use Q as above. Each query map below lands in Q by a table-membership,
row, nonkey and nonjudge proof. The inclusion Q → Query must read back
the indicated packet on every input. Disjointness is local to siblings
and to a parent against both child regions. Quarter leaves map the five
nonces to pairTag at their serial with the supplied loaded words.
A unary step maps a 129-bit endpoint to the unary packet at its serial
and degree, with the second triple zero. Half joins map two endpoints
to the parent pairTag packet at nonce zero. The endpoint decoder is
MenuChain.unpack encoded by the three words with high bit below two.
The two shifts in MenuChain.packet retain all 258 bits. Tip joins use
tipWords at the installed position and owner, then internal joins use
joinWords on the two label words per side. Use header, serial and depth
fields to separate sites. The selected pair table must enumerate the
initial alternating square order, as in the installed data.

On success of a tip subtree, invert the two joins and all unary steps.
At zero matched bits disc enumerates (j,k) for k < j then (k,j) for
k ≤ j at each j. Both children are full. Truncating this sequence gives
exactly the installed pair table at each requested index. Consequently
the quarter and half lists are the endpoint arrays for halfValue,
and the two half lists are duplicate free. Distinct square indices now
give distinct endpoint pairs, hence TipUnique by tip_eq_iff. This
conclusion is only used under Good. At higher nodes the same stopped
disc on the same two lists, threshold and physical cap reproduces the
pointwise tree of SignLogCapChildPhysicalTree2752 with its threshold
set to the old shape. No table value outside this model is used to
choose the shape or its packets.

For the machine link use one fixed installation description on the
row, preserving the menu inputs, position and pair table for every
replacement. On each v use the projected owner hash at raw u v.
It reads the nondraw packets at z and the judge packets at the draw
component. With the reference carry from the exterior, the remaining
execution input is a first return at this order under Good, no overflow
and false lost, followed by the successful owner endpoint within fuel.
These memory and return facts still require the installed execution
proof. They are separate from the slot estimates above.

## Building both sides from one packet embedding

Use a disjoint sum of *sites with their possible arguments*, recursively.
Separate the construction from the application to the installed address
map by the following types.

```lean
structure Built {P Q V : Type} (e : P ↪ Q) (s : Shape) (dec : Ans → V) where
  tree : TreeModel Q V
  fits : Fits tree s
  inside : tree.region ⊆ Set.range e
  decoder : tree.outDec = dec

structure Kit (V : Type) (s : Shape) (dec : Ans → V) where
  Port : Type
  build : ∀ {Q : Type} (e : Port ↪ Q), Built e s dec

def ownerKit (u : ℕ) : Kit Label (ownerSide u) labelDec

abbrev Ports (u : ℕ) := (ownerKit u).Port ⊕ (ownerKit u).Port

def model {Q : Type} (u : ℕ) (e : Ports u ↪ Q) : RootModel Q Label 0

theorem model_events {Q : Type} [Fintype Q] [DecidableEq Q]
    {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (e : Ports u ↪ Q) :
    CapEvents 0 (model u e).rootOf (model u e).ovfOf
```

At a leaf Port is Fin n. At a step it is child.Port ⊕ V. At a join
it is (child.Port ⊕ child.Port) ⊕ (V × V). Compose the embedding
with the two sum injections. Their ranges are disjoint by injectivity
and disjoint constructors, and each lies in the original range.
Therefore inside supplies both disjointness hypotheses for joinNode
and the single one for unaryStep. Pass the two smaller embeddings
recursively and retain the declared decoder and Fits. Recoding changes
only the decoder, leaving Port unchanged. The two root sides use the
same construction once more with no root packets in Port.

Use decoder d_b(a) = (a mod 2^b) + 2^b ((a[128..192) mod 131))
in Fin (2^(b+8)), with b=121 in the menu and b=120 at and above
the tip. Both retain every low j-bit projection for j ≤ 119 by
divisibility. At a zero-bit join match everything. At a positive
join compare both label values modulo 2^j. The decoder law then
gives precisely the lowBits comparison required by join. The tip
outputs d_120 widened to 129 bits, recoded to d_120 by reduction
modulo 2^128. After the two final sides are built, use the identity
label embedding, the low 120-bit law, and events.

To instantiate Works, take Q to be the nondraw factor. The remaining
named supplier is an injection e : Ports u ↪ Q at the installed place,
and the successful return implication in Works specialized to
root = (model u e).rootOf and ovf = (model u e).ovfOf. It need not
prove any probability, freshness, slot or list-length estimates.
