# Fixing the ring descent before installing the owner row

The owner model must choose its inputs before seeing any answers in
the installed row. Running the descent separately for each replacement
would allow those inputs to vary. Instead retain a common descent with
a universally quantified replay. In Signer.Scan.RingRows write

    OutsideEq h g := ∀ q, MaskClasses.row2752 q = none → h q = g q
    FixedStamp h s t b o :=
      Stamped h s t b o ∧
      ∀ g, OutsideEq h g → ∀ p, RowHeader s p → Stamped g s t b o.

For h = mask p (extend D ∅ u) and g = mask p (raw u v), OutsideEq
follows from extend_out. Every coordinate of R D 0 p has a nonempty
row. The projection either uses both original answers or erases both.

## Hashes in the induction

The ordinary descent visits rows j from 45 down to 2. Its serial for
column i and degree k is

    i · 2^14 + j · 2^26 + 256 + 256 · k.

For i < 2049 and k ≤ 255, the terms other than j · 2^26 total at most
33619968, strictly below 2^26. The serial fits in 64 bits and bits
26 through 31 read j. At a seed call x4 contains initial i j and the
second word is x4 + 8960 (k = 35). At a binary call x28 contains the
serial directly. Each unary call writes x28 − 256, changing k+1 to k.
Use the same site bound for every remaining k in that chain.

In all three cases the store at 4104 is the second word and the first
word is untouched. RowHeader gives low byte 231. With j ≥ 2 the
classifier recognizes none of the three owner ring cases, regardless
of the degree bits, and byte 231 precludes a draw. The query therefore
has no row, by Packets.row_none. OutsideEq identifies the answers,
so the existing seedRun, pairRun or linkRun under g reaches the same
state with its original cost. No assertion about the two menu rows
j = 0,1 is used.

## Propagate to the clear state

FixedStamp composes because the first Stamped.frame preserves 4096,
and weakens by weakening both witnesses. All ordinary steps are
independent of h. Carry this strengthened statement through the
recorded induction for both sides. At rowTrace the current row is j+1
with j ≥ 1, and site.bound and width_max supply the other bounds.
Thus descendLogged can also return a fixed stamp on the left, with
the same DescentLog under h. Metadata before the rows and copy after
them use ordinary steps and preserve endpoints under g. Apply the
recorded induction once to two identical starts and transport the left
stamp at installedHeader. This gives the same physical state at clear
for every replacement, with all original cost, ring field and storage
facts. The extra replay component may be erased by callers that need
only the old execution certificate.

The statement needed downstream is a fixed endpoint x, with
CopiedLog h d s x and for all g with OutsideEq h g a charge to x
and AtClear d x. No equality of hash functions inside the owner row,
and no assumption about unused label slots, enters this argument.
