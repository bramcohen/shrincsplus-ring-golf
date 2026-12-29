# Linked packets in the 2,752-byte reader

The [audit](VacuityAudit12_2752.md) identifies two dependencies in the
reader construction. The destination must allow the shared tape to
exchange words with a free cell. Also a linked packet omitted by all
four gates is treated as an ordinary query. Its first read then fails
to start or finish the intended link.

## Registration

Take the merge packet and both repeats for **all** possible inputs,
together with the first and repeat packets of every allowed site.
These queries are formed before sampling any service word. Each has
one block and low byte zero. A finite description is the subset of
one-block words satisfying one of those five conditions. This is a
mathematical index set, with no enumeration in the verifier.

Use [the upper extension](../../src/Uniform2752ReaderRegistration.lean).
Leave the recorded set R unchanged and enlarge U by the linked set
minus R. Restrict both the chain and fixed predicates to their original
domain U. On old upper cells the answer and hit test are unchanged.
New upper cells are free nonchain cells. Their answer is absent and
they cannot cause an upper input hit. Existing upper words are retained.
The extension preserves disjointness from R whenever it held initially.

Ring packets have low byte 231, so neither of the first two families
can decode these linked queries. If neither R nor U prescribes a linked
query on its old domain, every successful decode after extension is
free. There is at least one such decode. This handles even coincident
recorded and upper cells without reasoning about choice order.
The added packets are clear of framing, padding and deep cells.

[The registered board](../../src/Uniform2752ReaderRegistered.lean)
uses the same site for registration and staging. On unfixed inputs
the three key stages and two tip stages therefore reach their intended
routes. This does not assert that a particular physical cell is unfixed.
A prescribed packet must be accounted for by its record.

## Destination

See [the destination argument](ReaderLogAssembly2752.md) for the law
at each key pair. A finite check with one tape word and one free cell
illustrates why both coordinates are averaged. Exchanging them makes
the destination cell constant conditional on the tape, while the full
cell marginal remains uniform.

Run [the check](scripts/reader_registration2752.py) with Python in
isolated mode. It covers 64 membership and prescription combinations
for each of five stages and 16 tape and cell pairs. The rate check
assumes that any required predecessor has already been witnessed.
