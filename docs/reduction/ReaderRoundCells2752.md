# Physical HT3 links in R1

The pair of root values cannot itself identify the two slots. Even the
logical Tree forgets internal indices. Instead instrument the mathematical
scan, keeping the final heap and the two selected slot numbers. No machine
instruction is changed.

Use a certificate consisting of H : Heap and p : Option (Nat × Nat).
For some (i,j) require x17,x18 = slotAt 2 i, slotAt 3 j, and for each
2 ≤ k < 824 require Node for (H k).es with tipLR above or at 412 and
joinLR k below it. Existentially hide the capacity, which differs between
passes. Allow the Node witnesses at a state with identical memory. On none
no heap condition is needed. Require the flag to match the option.

1. Instrument firstPass by returning the last Half y alongside decide1 y.
   Repeat root_priced's fill_run bind, retaining y in each pure branch.
   The hit with no twins gives p as the head of y.q, both slot registers
   from hit and both Rep fields from fill_run. The root offer changes
   only PC. Apply descending_start to both Rep fields and pending k to
   get the required Nodes for retryHeap y. This flattening is valid even
   though we do not retry. Both retry branches retain the original
   RootOut and hence SignRetryAt. The index requirement for their
   continuation follows from fillP_indices applied before the decision.
2. For retry run SignRetryAt.down. Given H from batchDown, take p as
   the head of pairsB at frame 1. Repeat sign_root_pick retaining H,p.
   The first match lemma gives the head and Pair.left/right give the
   actual selected slot pointers via kid_ptr. The comparison preserves
   memory. FinishedFrames at 1 supplies all Nodes from the Kid fields.
   The miss branch has no selected slots.
3. Append liveCall.finish. This preserves the two registers and memory
   and sets the flag. silentSim and restrictedTrace followed by
   complete_same_hash identify the actual ordered requests with those of
   the instrumented scan. Apply sharedCalls directly to that scan. It is
   a single fixed computation for the given triples. The two certificates
   thus have identical H and p, without requiring injectivity of Tree.val.
4. Compare two successful states with this certificate. For any InList
   pointer in the first state, the common start and finish equations give
   an index below (H k).es.length and identify the pointer with slotAt.
   Applying both Node.slots there equates the two value words and both
   halves of the link word. With Records and root membership on the first
   side (as used by Inventory.selected), source_mem places every
   SaveTop.source in its frame. Induct upwards in the frame number to
   equate sources, using the root registers at 2,3 and the corresponding
   half of the parent link otherwise. Thus both physical words at every
   source agree. This includes the opposite tip at each leaf and both
   quotient sources. No relation between unused memory cells is needed.

## Discharging occupancy on an installed call

Use an installed witness indexed by sk,m,h, the return t and the list qs
of search queries. Its fields are a CommonPrefix from treeState (tailEntry
sk m) to some s, and a TopCompletion for the evaluated leaves from s to t
with qs. Such a witness exists by beforeTip and completeTop, using loaded
to identify the key. The search list excludes the leaf-builder prefix.

Compose the two paths to get a returnedPC prefix of length N. Independently
pricedReturn gives a joint-cut prefix of length K. Project by dualTrace
and apply Prefix.finish to both at N+K. Both stop at the first return, so
the states coincide by projection to the first component. Use the resulting
FirstSeek and WalkReturn to derive Inventory via installedBatchInsertion.
For a hit recover both InList facts by the two cases of Inventory.selected
before it forgets them. This discharges all three physical hypotheses of
topSourceDeterminism for any installed witness. The second witness only
needs its TopCompletion and agreement on the common search requests.
