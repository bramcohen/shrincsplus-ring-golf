# Mixed key paths on the physical grid

Refine the full setup scan by appending a fixed diagnostic program to
the keygen and all-sign runs. It computes Top.root Top.scanFull sk,
takes the default (0,0) on failure, narrows the resulting pair p, then
reads merge p and repeatQ 0 of that answer. It returns (p,A,B), with
A and B the two answers. It does not need to read the last repeat.
The extra footprint can only reduce the set of eligible outside
addresses. We make no assumption that this diagnostic trace is already
contained in the executable keygen trace.

Use the result of this program as the result of the combined scan.
Its interpretation is independent of the discarded keygen and
signing outputs. The setup equality thus identifies (p,A,B) on the
actual and masked tables. For coverage of keygen and every signer,
use the left summand of queryList_bind for the combined program and
the previous complete_mem characterization. The same real replay and
whole-session count apply to this enlarged setup.

At a usable copy the top pair is exactly the installed pair by
directScan. The two read values are the paid record's keyA and keyB.
Indeed the rootRead lemma on the attached menu and lastKeeps identifies
the actual and ordinary hash on the three canonical root cells.
Use this first at the merge and substitute the answer before using
it at repeat zero. Hence the pair and both intermediate values are
the same across usable copies of the refined frame.

Off shared, choose a usable record in this frame with no exception
on the current read relation. Its public key agrees with the actual
one by shared_key. For each of the three stages suppose either that
its address equals the corresponding paid canonical address, or that
it is an exterior first read. Transfer canonical addresses using the
triple equality above. Apply Records.selected_pair to this witness.
The result is either the original paid pair, or three strictly
ordered exterior first reads. This covers mixed paths without a
constancy premise for key targets. It leaves a separate obligation
for addresses inside the setup footprint other than canonical ones.
