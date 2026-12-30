# R1 at HT3 from the ordered simulation

Let s satisfy Top.Mem.sign_retrySeek ls s. The relevant input T is triples ls.
The segment starts after the silent frame setup in BootProof.beforeTip. Take
any Prefix and TracePrefix from s through the first returnedPC on the installed
image with hash h, final state t, length n and list qs. Then

    qs = Asked.calls h (fullPass T)
    t.getReg .x10 = (if (evalWithAnswerFn h (fullPass T)).isSome then 1 else 0)

On success the physical chosenPair is the widened narrow pair of the two
logical trees in that result. Retain the logical result itself, including
all subtrees, as the selected tree witness.

To prove this, use sign_terminal and append liveCall.finish as in sign_full,
retaining out.flag in both cases. On success use the unchanged x17,x18 and
memory to transport the pair. Apply silentSim to this strengthened simulation
and restrictedTrace to its machine computation. Ordered.simCalls identifies
the list exactly. complete_same_hash identifies the arbitrary prefix with
the constructed one, since both endpoints satisfy returnedPC.

For two such segments only T must be equal. For any OracleComp, two hashes
agreeing on the intersection of the lists of calls give identical lists and
results. Induct on the computation. In a query node both lists contain its
head, hence the branches coincide, and membership in either tail implies
membership in the corresponding whole list. Apply this to fullPass T.
This gives equal status, chosen pair on success, and identical logical
selected trees, so every function of those trees agrees. A separate physical
representation lemma is needed to identify a read along actual stored links
with a function of these trees. SignTerminal alone forgets those links.
