# A4 for the 2,752-byte key-generation plan

For every fixed sk the stated **717 / 2^142** holds. The additional charge is **0 uG**. In [TopKey](../../src/Uniform2752TopKey.lean), Plan.lost tests whether the top search returned none, before any fallback. This is a single shared key event. The bound does not include a later refusal of a signing offer. In [KeyFailure](../../src/Uniform2752KeyFailure.lean) those later losses require separate premises of the family. The conclusion here supplies covers, x and onMiss in that file for the actual plan.

Use the model equation of [KeygenTie](../../src/Top2752KeygenTie.lean), or more generally d.tree sk = Option.map f <$> Top.root scanFull sk. The function f is immaterial because Option.map preserves and reflects none. The [retained root](../../src/Top2752Retained.lean) evaluates the leaf computation first and then maps the selected pair over [fullPass](../../src/Top2752Recovery.lean). A pick in firstPass is a success even if a hypothetical continuation would fail. A miss therefore gives a retry and an empty rootPick after batchDown. This is the HT3 recovery algorithm. Replacing it by the six other capped signer searches would change the event.

The [recovery audit §4](TOP2752_RECOVERY_TEST_NOTE.md) identifies repeated queries in the examined list. Below I prove the required completion and independence statements on every table. One can bypass Batch.source and prove EmptyRoot directly by exposing the requested slots. I give that argument first and the Pass adapter at the end. No conclusion relies on frequencies in test runs.

## A canonical completion for every table

Fix T, the terminal triples, and the function h. All list indices below start at zero. Let c_v=cap v. For each v from 823 down to 2 define

* F_v, the list called complete by the lazy scan, of length at most c_v,
* E_v, the whole list including any additional reads for the batch,
* O_v, the ordered list of output positions before the node's own twin filtering, and
* U_v=loneB E_v O_v, the positions usable by its parent.

Attach to each occurrence in E_v the actual query that produced it. Its value is merkleNodeOf of h at that query. Indices in an internal entry refer to positions in the two child E lists. For a tip use the five tipP entries in nonce order for F=E and range 5 for O.

For a join let X=F_(2v), Y=F_(2v+1), b=|X|+|Y|. Define the ordered stream

    P_v = concat [newP v X Y s | s in range b].

F_v hashes the first c_v pairs in P_v in order, using askB on the two child E lists. Next let B_v be pairsB on the two child E lists with index lists U_(2v), U_(2v+1), truncated to c_v. Run useB on B_v starting with F_v and empty output indices. The resulting lists are E_v and O_v. This is an ordinary bottom-up definition with no reference to firstPass. In particular, when X and Y have unequal lengths, keep exactly the bound **b** of moreB. There is no premise that every Cartesian pair appears in P_v.

Here are list facts used below.

1. For an ordered index pair (a,b′) the only possible producing half-step in newP is 2a when b′<a and 2b′+1 otherwise. Its older-partner index appears at most once in a filtered range. All emitted indices are valid. Thus P_v and its prefixes have no repeated index pair, including when different pairs have equal payloads.
2. F_v is a prefix of E_v. Every index of O_v is valid and its entry has the source pair at the corresponding position in B_v. Induct on useB with es extending F_v. A found index is valid in F_v and has the two tested fields. A missing index is the current length before the append. All earlier entries persist. For tips O is nodup. Assuming the child O lists nodup, their filters U are nodup, so the nested filtered product and its truncation B_v have distinct pairs. The source identities imply O_v nodup. This proves the induction and also shows that E_v has no repeated **index pair** at internal v. Indeed new entries are exactly the distinct B_v pairs absent from F_v.
3. For internal v, |E_v|≤2c_v, |O_v|=|B_v|≤c_v. For tips |E_v|=|O_v|=5. Only |O_v| will be used as the number delivered.

### Why the state left by firstPass suffices

Use [the lazy definitions](../../src/Top2752Scan.lean) literally. For every reachable subtree maintain the following prefix facts. At a tip the current es is a prefix of F. At a join with saved (es,l,r,s,q), both child states satisfy the facts recursively. Their es lengths are ceil(s/2) and floor(s/2). Each has emitted exactly one entry on every successful request and zero on a failed request. Write P(<s) for the concatenation of the first s lists in the definition of P_v. Then

    map source es ++ q = P(<s),
    es = take |es| F_v,     |es|≤c_v,     s≤|X|+|Y|.

For the first equality read map source es as the list of (li,ri). The root fill needs only the child invariants. Initially the claims hold with zero lengths. Prove preservation by recursion on shape for nextP and induction on the remaining fillP fuel at a join.

* A tip adds precisely the next nonce if below five, else returns unchanged. At a full join nextP returns unchanged.
* A nonempty queue does not request a child. With empty queue and s=2a the left child is asked for entry a. On success its new length is a+1 and the peer length is a. The filtered range is exactly range a in both the current and completed lists. The new entry and all older peers agree with their F values by induction. Hence newP produces exactly the canonical block at s. At s=2a+1 the right child supplies entry a opposite a+1 older left entries, giving the identical conclusion. These equalities use the min in newP, so future child extensions cannot insert an older peer. The successful child increment gives s+1≤|X|+|Y|.
* A failed child may have changed its **descendants**. Its own output list has not grown and the induction facts still hold. The waiting parent advances neither the half-step nor its queue. A fill fuel exit also preserves the facts, regardless of its Boolean. When nextP consumes a head, askP uses the same child values as askB by prefix persistence. This is the next F entry because the old length was below the cap. Transfer the head from q to the end of map source es. In all other cases nextP emits nothing.

These statements are simultaneous with the success-length and failure-list claims used in the child steps. They impose no rule about whether decide1 retries due to a twin or due to an empty queue.

The two shapes partition indices 2…823. Each v has unique parent floor(v/2), the internal indices are below 412, and repeated doubling from 2 or 3 reaches a tip within nine edges. Consequently flatten preserves the local states without overlap. In batchDown 822 the entries above the current numeric index have already been completed, and the rest still contain their flattened states. At a tip tipsB finishes the five nonces. At a join take L.done and R.done in the already completed children. By induction these recover exactly X and Y. For moreB maintain the preceding stream equation while advancing s and consuming q. A sufficient remaining fuel is

    (c_v−|es|) + (|X|+|Y|−s).

The actual initial fuel c_v+L.done+R.done dominates it. A queue consumption reduces the first term. Opening a new block, even an empty one, reduces the second. If the fuel runs out under this invariant then the cap has been reached. Otherwise stopping at the cap or with empty q and s=b gives exactly F_v. The ensuing useB and loneB are the canonical operations. The completed node thus agrees on es, done and use. No equality of the saved s and q with those of a fresh start is needed or claimed. This proves the induction. In particular on any miss

    pairsB 1 E₂ E₃ U₂ U₃ = [].

It follows by unfolding rootPick, Option.map and head?. There is no conditioning on the probability of reaching retry.

## The coordinates of a draw

Use D sk equal to the union of the required footprint of the lifted lost computation and the finite set of **all one-block queries**. The latter is the image of all 512-bit buffers under b ↦ ⟨0,b⟩ in the Query sigma type. Do not take univ on the unbounded Query type. This choice gives covers by inclusion and makes all the hypothetical completion reads available even on a first-pass success. For g:D→BitVec 256 put h=extend D ∅ g. On each of these one-block inputs use the defining in-table case of extend.

Here is a choice of fixed domains. For each child v reserve all one-block buffers matching these fields in word zero, with all other bits free.

| v | tag | kind | layer | idx1 | idx2 |
|---|---:|---:|---:|---|---|
| 412…823 | 0 | 1 | 3 | leafOf v | 0 |
| 2…411 | 0 | 2 | 3 | v−2^d | 8−d where d=floor(log₂ v) |

Call this set A_v, as a subtype of D. In [TreePackets](../../src/Alias29TreePackets.lean) these are the consecutive bit fields of widths 8,4,4,12,5. Read the packed words by [unpackWord_packWords](../../src/Alias29Query.lean). The tip indices v−100 and v−512 give the disjoint ranges 312…411 and 0…311. The join level recovers d and then idx1 recovers v. Thus different domains are disjoint, including across depths. Each has at least 2^15 members by varying 15 bits in word seven. Tip nonces 0…4 are distinguished at bit offset 33. For fixed join j, joinQuery is injective on ordered Node pairs. Words 2…5 give the two low 128-bit parts and bits 40,41 give their remaining bits. No wrap occurs in the header.

The preparation of T is outside all these domains. In [Leaves](../../src/Top2752Leaves.lean), refresh uses coefsM with wirePrfHt of tag 1. Both wireF and wireFold use kind 0 of tag 0. Induct through seqM, chain, chains and walk. If two tables agree off the reserved domains they give the same T because each next query has equal arguments and an equal reply. No independence of the different prepared triples is required.

Fix i:Site, j=i.val+1, l=2j, r=2j+1 and A=A_l∪A_r. Use c=(spec i).child. By [schedule](../../src/Uniform2752TopScan.lean) c_l=c_r=c and 4c≤2^15. The Draw fields can now be given as follows.

    N = 2^120                 k = 4c
    addresses = |A|
    Prefix = ((D outside A) → BitVec 256) × (A → BitVec 136)

Choose an enumeration e:Fin addresses ≃ A. For split, retain the entire answer off A and its high 136 bits inside A. At coordinate u store the low 120 bits of g(e u) as a member of Fin N. The inverse at an address in A takes the coordinate at e.symm and adds 2^120 times the high part. This is below 2^256. Division and remainder prove both inverse identities by function extensionality. Prefix is finite and has the zero element. The numeric fields wide and maximum follow immediately. This construction uses separate splits on the **same** table for the 411 sites.

### What the prefix determines

At a prefix p compute the canonical completion with the missing coordinates set to zero. Let Q_v be the list of attached queries of E_v, with multiplicity. For v=l,r, both Q_v and O_v are unchanged under every completion of p.

To prove this, the leaf preparation is fixed by the preceding tag argument. For any strict descendant of l or r the entire canonical data are fixed by descending numerical induction. Its children are fixed and its own queries have domains disjoint from A. Now at l or r, a tip uses the same five addresses with O=range 5. For a join the two child lists, their usable positions, P_v and B_v are fixed. Thus the source-index sequence of F_v and the queries at those indices are fixed. The useB search tests only li and ri of F_v. Its branch, found index or appended position, new source fields and query are determined without reading the value of a local answer. Induction on the remaining B_v proves the claim. In particular this argument does **not** put U_l or U_r in the prefix. Those depend on the withheld values. Nor does the prefix decide whether the first pass actually retries.

### The occurrences selected for delivery

The following two statements are deterministic.

* Every selected position a∈O_v has a singleton query class in Q_v.
* Two different occurrences in Q_v can ask the same query only outside O_v.

For tips use the nonce. At a join let (b,d) be the source of a. Both b and d belong to the respective child U lists. By loneB the full child value occurs only once in its entire E list on each side. If another occurrence asked the same query, injectivity on the ordered operand values forces its two source indices to be b and d. The distinct-index-pair fact from the canonical construction makes it the same occurrence. This proves both statements, allowing equal **answers** at distinct addresses. Neither statement assumes that hash values are collision free.

For loc p take the left and right lists of distinct queries in first-occurrence order and concatenate them. They are disjoint by domain separation, and their combined length is at most 4c. Extend this list without repeats to length 4c using the first unused addresses of A in enumeration order. There are enough since |A|≥2^15. Map its indexed entries through e.symm. This gives the required embedding Fin k ↪ Fin addresses. Let σ_v(a) be the index of query Q_v[a] in this list. It is defined on every occurrence, injective on O_v, and a selected occurrence shares its index with no other occurrence of its list. Define left p and right p as the finite images of the two O lists under σ. These are well-defined functions of p by the preceding paragraph. Their cardinalities are exactly the two output lengths, and they are disjoint.

## The delivery inequality on every miss

At the actual table g use p=(split g).1 and w(u)=(split g).2 (loc p u). For a position a of either E list,

    w(σ_v(a)).val = (E_v[a].v).toNat mod 2^120.

Indeed merkleNodeOf adds a digit below 131 times 2^120 to the low 120 bits. Its value fits 129 bits. Equality of two full stored nodes implies equality of these projected values. If a∈O_v and Uniq univ w (σ_v(a)), no other occurrence can have the same full value. Such an occurrence would have a different slot by the singleton query class and an equal w, contradicting uniqueness. Hence a∈U_v. The reverse implication is unnecessary. Dummy slots, projected collisions and cross-side collisions can only remove counted pairs.

Take a pair in the finite set counted by [cntU](../../src/Alias29PortNode.lean). Each selected slot has a unique inverse in its O list. By the previous paragraph both inverse positions are usable. The final residue equality is exactly agree j by the projection formula. Thus the ordered pair occurs in pairsB j on the actual usable children. This map to pairs is injective since applying the two σ maps recovers the input. Consequently

    matchesKept ≤ length (pairsB j E_l E_r U_l U_r).

There is no appeal to an average in this implication. On the miss take delivered 1=0, delivered v=|O_v| for v=2…823 and zero elsewhere. Tips deliver five. If both children are full, the selected cardinalities and disjointness give Draw.ready. At a nonroot node take min with the target on both sides. The right side becomes |B_j|=|O_j| by take and useB. At the root the right side is zero by the empty rootPick. This is exactly EmptyRoot with its implication at every site. In particular it proves onMiss for each g, even on a table with arbitrary repeated answers.

## Optional reuse of TopPairs

For [Pass.emptyRoot](../../src/Uniform2752TopPairs.lean), take the local batch positions to be the distinct queries of Q_v in first-occurrence order. Use their full node values, allowing equal values at different positions. Write ψ_v for the local first-occurrence index. Map O_v through ψ_v in order. At each resulting position set source to the two child ψ images of the original source indices. This is unambiguous by singleton classes. Elsewhere set source arbitrarily.

For any selected a, a second full-value occurrence before compression gives a second position after compression, because its query differs from that of a. Conversely a second position after compression supplies an original occurrence at a different query. Thus the test for count exactly one is equivalent at each selected position. Filtering commutes with the ordered map, so loneP is precisely the mapped U_v. The nested filters, product order and take in clipped then give Pass.records by the useB source identity. Tips have five distinct queries in nonce order. At the root the mapped pair list is empty. Use low120 as project and the injections of the two compressed lists into the concatenated padded list as Placement.slot. The split read equation gives reads, and the definitions give selected and apart. This realizes Aligned without any injectivity claim about all raw occurrences.

## Charge

Apply Plan.lost_bound with the above D, draws and onMiss, or use empty_short and root_paid as in TopKey. The schedule has 102 sites at four units and 309 at one, totaling 717. The single charge remains 717/2^142, within both key_direct and key_split. Enlarging D changes no run and adds no charged queries. The proof uses no probability estimate for a confluence exception, duplicate query or retry event. It supplies the probabilistic A4 premise for the scan model and leaves its separate image simulation and signing failure bills as their own obligations.

## Checks on the A4 interfaces

**Tip parents.** With j=i.val+1, both children are tips exactly when
206 ≤ j ≤ 411. Indeed 2j ≥ 412 then, while j ≤ 205 gives 2j+1 ≤ 411.
There is no mixed site. On 206…255 the row is (1,5,14), and on
256…411 it is (1,5,13), in modulus, child, target order in
[TopScan](../../src/Uniform2752TopScan.lean). Thus c=5 throughout
these 206 sites. Equivalently rewrite c back to cap (2j) by schedule
and reduce the tip branch of cap. The two five-entry lists together
use ten of 4c=20 slots. For j ≤ 205 each child uses at most c initial
and c additional entries by the two truncations, so 4c also suffices
there. This count allows repeated queries.

**Enlarging the domain.** Set p=d.lost sk and D₀ to the footprint of
its lift. Couple a uniform table on D with its restriction to D₀.
Every restriction has exactly (2^256)^|D ∖ D₀| extensions, hence
the restricted table is uniform. Run p against both extensions by
the default answer outside each domain. At the initial node and
after each common prefix, a next query lies in D₀ by the footprint
definition, which takes the union over all continuations. It therefore
gets the same answer and selects the same continuation. Induction
through the computation gives identical ordered requests, including
repeats, and identical return. In particular mapping isNone at the
end changes no requests. The distributional step is exactly
[withRandomOracle_eager](../../src/HonestOracleEager.lean) used in
Plan.lost_bound. The extra table entries and canonical completion
are used to define events on this finite probability space. No
completion call is inserted into the running program, so the
charged trace is unchanged.

**Allowances.** At common denominator 2^142, the direct allowance
has numerator 2047·2³=16376 and the split allowance has numerator
28·2⁹=14336. Both exceed 717. These are the two comparisons already
proved as key_direct and key_split in [KeyFailure](../../src/Uniform2752KeyFailure.lean).
They are alternative uses of the same event.

**Model.** [Top2752KeygenTie](../../src/Top2752KeygenTie.lean)
lines 100–103 defines plan and proves Alias29.U2752.KeygenTie.model
by reflexivity for every sk with f=narrow. The generic
keygen_budget_map takes the model as a hypothesis for arbitrary d.
The reflexivity proof identifies the scan plan only. Relating its
execution to the image still requires the separate simulation facts.
