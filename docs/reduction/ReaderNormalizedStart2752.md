# Synthetic entry to the isolated owner search

## 1. Total reset for the log image

In the A5 namespace with the opens of SignLogA5Seek2752 and
SignLogA5Offers2752, add the following statement. Use the same
`Packets` namespace as OfferAt, and `LogCap` from Alias29.U2752.
The bound on y allows even a carry outside the normal target range.

```lean
theorem isolatedStart (p : Place) (y : ℕ) (hy : y < 2^64)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ S b : MachineState,
      SearchStart (Attached.Route.height p) S b ∧ OfferAt p b ∧
      (b.getMem 0x18f0).toNat = y ∧ LogCap.HasCounts b ∧
      FreshCounters b ∧
      Stores.Owner.LogRows.JoinHeaders.Installed (Attached.Route.height p) b ∧
      Stores.Menu.High (initialState legacy2752 .sign input) b ∧
      (∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 → b.getMem a = 0) ∧
      b.getMem 5120 = 0
```

Take d = height p and n = d.value.toNat. The three constructors
give 4 ≤ n ≤ 6 and d.count = 2^n. Construct a single constant
count bank as follows. Apply Signer.Counts.run to initialMachine
with PC set to 4332. The whole required memory interval is zero.
Apply Signer.Narrow.run at the resulting Done.pc and use
allCounts.from_rows with the identity last frame. This yields
a state C with HasCounts. These are proofs of existence of
constant data. No steps in these two auxiliary constructions
are charged to the owner trace.

Form S with zero memory except for the following disjoint ranges
and single words. Copy C on [0x10000,0x40000) and the initial
state on [0xff6000,∞). Write the 64-bit encodings of Packets.pos p,
p.1.val, n and y at 4320, 4328, 4376 and 0x18f0 respectively.
Use Packets.pos_lt, the first coordinate bound and hy to remove
the reductions. Registers can start at zero. In particular
MenuMiss.degree at both indices is zero by the byte definition
on 5120, so Parameters.of_loaded applies. At the high addresses
any one fixed input suffices. To compare to another initial state,
unfold initialState as in SignLookupTable2752 (file SignLookupTable).
The common image data is written first. The two subsequent 32-byte
writes start at 0 and 48. Expand each as the four word writes,
each address strictly below 80. A final register write leaves
memory unchanged. This argument gives equality even outside the
range covered by initial_data. For the log image use its identical
sign data and base as in the existing loaded-parameters comparison.

Make u from S by writing RingMeta.item S i at 5184+8i for i < 46,
setting PC to 0x6d8c, x2 to 0x18d0, x19 to 0x44000 and x26 to
the word 2^n. The metadata sources throughout are S. There is no
recursive definition involving the fresh record. The record
addresses are injective by RingMeta.slot_nat and confined to
[5184,5552). Therefore the fields, saved interval, RetryWord,
Bitmap.Region and RingRows.InputStorage all agree with S by
the defining inequalities and finite list of low retry words.

For AtClear.copies take u itself as the source in Row2.Output.
The field source at 8192 and destination 0x70018 have zero
lanes. For siblings the source 8288+32i and destination
0x70060+24i for i < 44 also have zero lanes at offsets 0,8,16.
For labels the source and destination are literally the same
address 0x44000+32i by the choice of x19. The other-memory
condition is reflexive. This proves AtClear n S u including all
its metadata and frame fields. No ring computation or scan
history is required to inhabit this predicate.

Apply seekHeaders at any one fixed hash, for instance the
constant zero function. Keep its SearchStart, KeptCopy,
FreshCounters and JoinHeaders.Installed. Use SearchStart.ready.fields
for 4320, 4328 and 5120, ready.saved for 0x18f0, ready.retry
for the high data and KeptCopy.labels on the entire zero bank.
Use allCounts.preserve via SearchStart.storage and CountCell.bounds
inside [0x10000,0x40000). This completes the construction.
In particular every MenuChain.load on either side of a valid
quarter is the zero triple by expansion of the three lanes,
since the last possible byte offset of a word start is
32*(8*64-1)+16. The metadata at 0x1440 and 0x1448 must be
taken from the constructed records. Setting the entire words
to zero after producing the records would invalidate AtClear.

Choose this pair once as a function of p and y using a fixed
input. The seek state b carries 1150000 offers and pad zero by
FreshCounters.amount. The older 722181 constant cannot be used
for this image. The paired inventory and cleared heads follow
by SearchStart.installed and the construction of ComparedSearch.initial
on the two Ready witnesses, using OfferAt.pos on each side
for the packet equality. This construction neither samples a block
nor selects any paid witness.

## 2. First return and the row decision

Use ReaderPhysicalExit2752 (astra-w19, 25aaec792) and
ReaderMeasureReturn2752. In the latter namespace open the
former TreeExit and exitUnique with Issue.ownerStop. Define

```lean
def zeroExit (s : MachineState) (_ : ℕ) :=
  (∃ l : Height, s.pc = resume l) ∧ s.getReg .x10 = 0

theorem at_return {g : Hash} {s t : MachineState} {n : ℕ}
    (pre : Prefix (sub.image .sign) g cut s t n) (out : TreeExit t) :
    first zeroExit g s ↔ t.getReg .x10 = 1
```

From first obtain the hit prefix. Its endpoint is a TreeExit.
Apply exitUnique to pre and that prefix and transport the register
equality. Conversely use n itself and the height in out. Any
earlier hit gives another TreeExit, contradicting equality of
lengths by exitUnique. Any earlier prefix ending at zeroExit
also gives a TreeExit by the other disjunct. This excludes every
k simultaneously. Here cut is definitionally ownerStop. In
particular no step identifying a successful writer is needed.
Status four is outside this definition, and the existing dry
continuation to Back zero must be included.

More explicitly, take b from §1 for the carried target k.val.
Define an option O on every block by choosing a tuple (n,t)
satisfying Prefix to t at n and TreeExit t, otherwise none.
By exitUnique this tuple is single valued. Use the interpreter's
observed states at 0 through n and the actual ordered query list
through n as its trace, retaining repeats. There is no bounded
search or selection of a shortest program witness. For any
finite tuple the first coordinate is the number of executed steps.
By the preceding theorem the underlying mask bit is true for a
successful first return exactly when this option contains a
state with x10 = 1. The owner zero W is its negation. The none
case follows because any Hit itself supplies the missing tuple.

Use the following precise input convention. For a normalized
row z set g to Owner.extend p z restricted to E(p), zero
elsewhere. E(p) consists of

* public queries satisfying the test in ReaderPhysicalPublic
  **and** row2752 q = some (.leaf p),
* ringQuery r at this packed position with r.row = 0 or
  r.degree.val < 7,
* ringQuery (packets p Z₀ i) at the all-zero pair for each
  genuine site and nonce index i.

The last coordinates of z contain the full answers at the
respective genuine operands by the quarter change of base.
The normalization of the source product itself remains the
operand permutation on all coordinates. The restriction is a
projection inside the decision function only. It does not
assign zeros to the unused random variables in that product.
In particular a value discarded at a noncanonical quarter
packet cannot influence even an unreachable search. This
avoids requiring a read theorem on an untyped infinite execution.

For clarity in the namespace of ReaderMeasureOwner2752, with
the variable E : P → Query → Prop, use

```lean
def focus (p : P) (z : Row D p) : Row D p := fun j =>
  if E p ((layoutDeep D).leaf.block p j).val then z j else 0

theorem focused (p : P) (z : Row D p) (q : Query) :
    extend p (focus E p z) q = if E p q then extend p z q else 0
```

If q has a witness j use on_row twice and unfold focus at j.
Otherwise both extensions are zero. Use classical decidability.
In normalized replace the argument of extend by focus E p z.
All three upper calls and the owner t and nb are unchanged.
In particular nb_F is unchanged. For Kept.replace the letters
premise needs to cover only reads in E, since for other queries
the displayed equality is constant. Apply first_retained on
the two focused hashes with this case split at each read.
One can also prove Replacement directly from equality of the
option's success bit at the common carry. These are statements
about the filtered predicate throughout. No equality to an
unfiltered arbitrary-input program is asserted.

The extra row test in the public part matters. In general
permitted allows row none. At an actual offer use the calculation
in Packets.offer_permitted through its final rewrite of kindRow
to some, before forgetting the row. At a root or join take
the exact classifier c from root_permitted or join_permitted.
After classify_of and c, htOfKind is none and offerWords is
none by the tag. placeOf reduces to some of w1 mod 2^48 at a
root or some of w1 at a join. The place equations supplied at
the calls give pos p, so pos_addr completes both equalities.
Ring packets use Count.ringRowAt. Take the finite domain D
containing the one-block book for these calls. If necessary
include all (0,w) by finite union at the initial domain choice.
The ambient finite support extension and marginalization of
unused independent coordinates are unchanged.

## 3. Extracting the finite cache control

Use the rank types of ReaderPhysicalLive2752 and the definitions
in Uniform2752NonceRankMap. On a one return at t, create a
Snapshot r with the route height, §1 state b as before, t as
after, MenuMiss.header b as header and

    kept = Finset.univ.filter (fun z => Hot t z).

For the size field split on the three route heights as for the
original Snapshot. Thus r.Returns t by reflexive flags, children
and roots, and Hot r.after z iff z ∈ r.kept by filter membership.
Take r.present and r.pick, never r.readFill on the synthetic
post-state. Take labels from Count.vectorAt p Z₀ g, filtered
to present ranks. Use increasing rank order as in the existing
finite set enumeration. This fixes the ordering convention in
ReaderNormalizedControl §2. Only membership, Nodup and the
distinguished rank are used. Keep the machine trace itself in
chronological order.

For an arbitrary successful return also check r.Covered and
that every prefix request through n is public as in §2 or
belongs to the following set. For each present quarter rank
include its base packet at Z₀ and the seven stepPort calls
on the successive inputs in qValue. For each present half rank
include its pairRead and the seven stepPort calls of hValue.
The two endValue computations use present child ranks by
linked. This is a finite test on the trace and the projected
values at present ranks. Equivalently check the full ordered
query list at n, since the query list of every prefix is an
initial segment by induction on the steps. For cache success
require both checks, the successful exit and higher presence.
On failure of any condition take empty lists and no picks.
For activation then require Nodup as in Supplier.Cache.active.
No such additional checks enter W. In particular an unchecked
one return gets the inactive retention rule. This does not
amount to assuming an arbitrary failure is a refusal.

The following replacement for the Realized parameters in
ReaderPhysicalFlags suffices. In its namespace take

```lean
theorem controlOfHot {p : P} {r s : Snapshot p} {i : MachineState}
    (l : r.Returns i) (u : s.Returns i)
    (hl : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (hu : ∀ z, Hot s.after z ↔ z ∈ s.kept) :
    r.present = s.present ∧ r.pick = s.pick
```

Use l.same u. Its flag equivalence composed between the
reverse hl and forward hu gives membership for each (o,j).
A quarter tests just this membership. For a linked half
transport each witness k keeping ptr unchanged. Convert its
membership back to the Hot hypothesis with hl or hu to use
the child equation of SameFlags, and transport both child
memberships as for quarters. This proves present equality
by extensionality and propext. Rewrite the two root pointers
by SameFlags.roots and repeat the link argument in matchesPointer.
In its quarter branch the needed child equality at the selected
half must hold. For that branch use a Covered witness at the
parent side to exhibit a hot half slot at that pointer.
Accordingly **include** `(covered : r.Covered)` before the colon
in controlOfHot when using this argument. Transport Covered to
s by the same links and roots. Equal predicates give identical
pick by proof irrelevance, including the default. No choice of
physical reading on the synthetic side occurs.
