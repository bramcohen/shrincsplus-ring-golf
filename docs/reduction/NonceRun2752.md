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
