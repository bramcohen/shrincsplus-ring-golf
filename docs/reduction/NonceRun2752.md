# Nonce replay on the installed signer

The statements use SignerLog.sub, the target stages at 3dd9a2d99,
the PM destination of ReaderPMPhysical2752, and the LocalRecord replay
from LocalRecordCuts2752. The starting interface is
[NonceRisk2752](NonceRisk2752.md). This note distinguishes an isolated
record from the public service prefix.

## Exact deletion addresses

For p : FitsCert.P, z : Zeros p, j : Nonces p, prove

    packetRow : row2752 (ringQuery (packets p z j)) = some (.leaf p).

The packet is definitionally the query of OwnerModel.Atom.ring with
row 1, site siteIndex p j.1, degree 7, nonce j.2 and the two labels
z j.1. In particular Keys.pos and Physical.packed have identical
nested radix expressions. Apply Atom.row. This includes all five
nonces and does not depend on a successful or examined menu.

## A RecordRun for a target computation

Fix hb : Bank.book ⊆ D and a PM fibre equation

    retain (quarter_book hb) p deep b old =
      retain (quarter_book hb) p deep c newTable.

Write Away p q for row2752 q ≠ some (.leaf p). For any
program x : OracleComp HashSpec α with QAll (Away p) x, construct

    isolatedRun : RecordRun D B (Option α) p.

Use a complete isolated evaluation as a single transition. Initially
there is no output. The next state is some (evalWithAnswerFn h x),
where h extends the given table with empty cache and zero elsewhere.
Read all coordinates in D satisfying Away p. These form a conservative
support. Every actual query belongs to the footprint and hence is away.
Agreement of tables on the support implies agreement of extended hashes
on every call, including outside D. Apply eval_on_calls. Any deleted
coordinate in the support contradicts packetRow. Now RecordRun.agree at
one gives equality of the two outputs by injectivity of some. This
supplies the locality, initialization, step and misses fields directly.

Concrete instances are the three upper stages s3, s2, s1 of S sk m sa a
with any incoming carries, and s0 at any place other than p. The
stage3 through stage0 guards force a classified read to have exactly
their address. None of the three upper constructors is a leaf.
For a whole visit at r ≠ p, ownRows forces a classified read to be
addr i.val r for one of four indices. Only index zero is a leaf and
would force r = p. Thus a whole visit there is an isolated record,
including startup and all intermediate dependencies. At p this argument
only covers the upper stages. In particular it must not be applied to
the owner at p.

These instances are for arbitrary equal retained projections. Taking
the tables to be destination copies and deep to be deepAtPlace gives
the same cells as physicalIssue by actualCells. RecordTests uses an
arbitrary fixed test on the common output, with the time index as its
other input. There is no condition on which branch the computation took.

## A first public request in Run

Use the gate G, the service of its own schema and tape d, raw tree t and
label vector x. A quarter locator L takes the packed position and the
site index to the two required zero locations. Require the address
identity G.Q.zeros r = L r.p r.site for quarter packets. This identity
is a property of the gate layout, independent of history. Define

    siteZeros p i = (G.Q.Z left, G.Q.Z right)
      where (left,right) = L (widen (packed p)) (siteIndex p i)
    deletedAt p i = ∃ j es, Ask service t x i
      (ringQuery (packets p (siteZeros p) j)) es
    releasedAt p i = ∃ j, G.zavail (Run service t x i).1.2
      (G.Q.zeros (packets p (siteZeros p) j)).1 = true

For each i with deletedAt p i and no earlier deletion prove

    FirstAsk p (releasedAt p i)
      (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) i).

For any fixed query q, induction on i proves that no earlier Ask of q
implies an empty cache lookup in Run at i. The initial history is empty.
A done step preserves it. An issue adds a nonread event. An ask adds
a read of a different query, since equality would give the prohibited
Ask at the immediately preceding index. This proves freshness for the
chosen j without needing an extra trace field. The operand equality is
the first projection of the locator identity. Unavailability of the
first operand follows by inserting j into releasedAt if it is available.
Apply FirstAsk.seen with the actual history and continuation. In
particular the chosen packet may be any of the five nonces. This
implication is independent of Clear, so it also applies to a prefix
in which a deleted cell really is queried.
