# Narrow normalized answers and read a synthetic snapshot

Apply ReaderPhysicalSynthetic2752 at the start of
ReaderNormalizedStart2752 §1, 5615f31a7. Its last memory interval
gives the zero load by expanding the three words and
8*h.count ≤ 512. The bound y < 2^64 follows for every physical
comparison by f.target and the word bound. Use any one fixed
input in the isolated definition. ReaderPhysicalAcross gives the
required high equality even when that input is different.

## The only answers needed

Let p be fixed, Q the normalized quarter family at Z₀, and T the
actual physical table with deep zeros Z. The following values
suffice for the comparison function g in ReaderPhysicalSynthetic.

1. On Pub p return T. At the normalized quarter packet of each
   nonce index return T at the same index based at Z.
2. On the ring requests of stepPort p at rows zero and one
   for all legal sites and predecessor labels, return T. On
   joinPacket p for legal half sites and all pairs of child
   labels return T. These are ordinary unary and half accesses,
   including the unary whose **output** is degree zero.
3. Return zero elsewhere.

These assignments are compatible. Pub has byte 0 or 4, the other
cases 231. The quarter embedding is injective under ringQuery,
and the other ring cases have degree below seven or row zero.
The full LeafStable assumption may mention malformed ring values,
so use the following restriction of its proof. At any actual quarter
site and tuple entry i, the two initial words agree by item 1.
Induct on d ≤ 7 in trail. The successor at d+1 uses stepPort at
degree 6−d with the common previous projection. Item 2 identifies
the query answers. This proves equality at every qValue and in
particular at both endValue children of every half. Rewrite those
two operands in pairRead. The corresponding joinPacket is covered
by item 2, and the same induction now applies at the half site.
This proves the vector equation required by Synthetic. The site
bounds are siteIndex and hs from ReaderPMQuarter and NonceRankMap.
No answer at a nonzero quarter operand on the synthetic side is
needed. This proof also works if the retained public set is a
superset of Pub, using T on the actual Pub queries only.

Define the ordinary normalized hash with the analogous cases
using the ordinary table and its genuine tuple. On an active
trace compare it to g only on recorded requests as in Synthetic.
On an inactive place the whole indicated block is retained.
This distinction avoids assuming preservation of unvisited
unary values on an active place.

## SameFlags with a synthetic right side

Use the namespace and opens of ReaderPhysicalFlags2752 inside
Snapshot. The exact generalization of the two conclusions is

~~~lean
def ExactHot (s : Snapshot p) : Prop :=
  ∀ z : Slot s.height, Hot s.after z ↔ z ∈ s.kept

theorem syntheticControl (left : r.Realized sk q) (right : ExactHot s)
    (same : r.SameFlags s) :
    (∀ o t i, r.present o t i ↔ s.present o t i) ∧
    (∀ o t, r.pick o t = s.pick o t)
~~~

In SameFlags.member replace hot_iff right by right. In quarterMem,
link, presentEq, matchesEq and pickEq forward this weaker argument.
Link uses only hot_iff left at the concrete half after opening its
membership existential. In matchesEq, pointerLive is invoked on
the *left* at side (t.val−2)/2. Its pointer equation and same.roots
identify a common address, after which same.child compares the
ordered child at the low bit of t.val−2. Thus the only pointerLive
input still has a genuine Realized witness. Equality of the whole
matchesPointer predicate identifies both dependent choices by
rewriting, even in the absent case. These arguments give both
conjuncts. The stronger old theorem follows by hot_iff on the
right as well.

For a synthetic return j use after = j, kept = univ.filter (Hot j)
at its height, and the specified owner count equality. The before
and header data are unused by present and pick. ExactHot follows
by mem_filter. Returns j holds by reflexivity for this snapshot.
Given the corresponding physical snapshot r, compose its physical
Returns at i with the paired observations across i,j. For the child
field transport hotness via the physical flags before using links.
For the root field compose the two ownerHalf equations. This gives
r.Returns j, hence SameFlags by Returns.same. Apply syntheticControl
in this orientation. No synthetic Realized, paid receipt or
valid packing data have been constructed.

For a normalized block never visited by any physical trial the
second argument alone does not imply pointerLive or even legal
ranks at every hot half. That part belongs to the independent
isolated trace analysis, or can be separately guarded when
defining the source. The transfer above concerns actual completed
successful visits.
