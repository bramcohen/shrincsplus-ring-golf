# List proof sharing for the recovery deduplication certificate

RS-47, generic list subpart of `Top2752RecoveryDedup.lean`. The original list programs supply all ordering evidence. In particular `dedupAcc` scans from the left and appends an element only on its first unrecorded occurrence. `mapPairsBounded` walks the pairs in the existing order, which is used before taking a prefix. The following replacements concern theorem proofs.

## Count and index adapters

The existing `ShrincsGolfCandidate.Match.count_map_eq_one` in `Alias29PortSignerScan` gives the key equivalence for any map g on a duplicate-free list of source positions. The import closure of `Top2752RecoveryDedup` does not contain that module. A light shared list lemma can carry the existing proof with no dependency on the signer scan. If that extraction would require a wider import change, the same proof below can stay local. The count arithmetic also appears in the directly imported `Uniform2752TopPairs`, in `Batch.Placement.lone`.

To obtain `count_eq_one_iff_unique l i`, instantiate the count lemma at the list `List.finRange l.length`, map `l.get`, and position i. The positions are duplicate-free by `List.nodup_finRange`, and every bounded position is in the list. Rewrite `List.map_get_finRange`. The resulting right side is that every position j distinct from i has `l.get j ≠ l.get i`. This is equivalent to `∀ j, l.get j = l.get i → j = i` by taking the contrapositive at each j.

For a local proof, count on the image and rewrite with `List.count_eq_countP`, `List.countP_map`, and `List.countP_eq_length_filter`. The result counts the positions whose value equals `l.get i`. That filtered list contains i. If its length is one, it equals a singleton and its only element is i. Conversely, if all its positions are i, it is a duplicate-free list with exactly the singleton's membership and hence a permutation of it. The singleton permutation theorem gives the desired length.

Two smaller adapters use existing library proofs. For `nodup_get_inj`, use `hnd.get_inj_iff.mp` on equality of the two `List.get` values. The existing `memPos_get_of_nodup` then uses this adapter and `get_memPos` as before. For `list_fin_eq_of_map_val`, use `List.map_injective_iff.mpr` with injectivity of `Fin.val`, obtained by `Fin.ext`. This uses equality of ordered lists.

## Bounded mapping

In both irrelevance lemmas the only varying argument is a proof of the same proposition. Lean's proof irrelevance makes the two applications definitionally equal. Thus `mapBounded_irrel` and `mapPairsBounded_irrel` each have a reflexive proof. The same observation reconciles bound proofs after restricting a list by filter or take.

For further proof sharing, instantiate `List.pmap` with predicate `fun k => k < B` for `mapBounded`. For `mapPairsBounded`, the predicate is `fun p => p.1 < BL ∧ p.2 < BR` and the mapper reads each field with its corresponding component proof. The equality between the custom recursion and each pmap is proved by induction on the input list. The empty case reduces, and in the cons case the head maps are definitionally equal by proof irrelevance. Restrict the predicate proof to the tail and apply the induction hypothesis.

This permits using one set of pmap laws for both families while retaining the current executable definitions. Transport the length, map, pointwise congruence, filter, append and take facts through those equalities. For map followed by an ordinary mapper, first use the map law and then pointwise equality. For equality with an ordinary map, apply pointwise equality against the mapper that ignores the proof argument. For the empty-list criterion, length preservation gives both implications. Prefer library lemmas when already imported. The existing proofs remain short enough to keep cases where a wrapper plus an additional generalized lemma would increase the footprint.

## Inventory and check

In `ee9516ae9`, the two injectivity adapters, count equivalence, and two irrelevance proofs occupy 4,135 raw source bytes in total, including their statements. The nine other bounded-map declarations discussed above occupy 4,404 raw bytes. These are gross declaration counts. Adding a copy of `count_map_eq_one` in the new consumer would reduce the benefit, so retain one shared proof if both consumers participate. No Lean proof edit or packed measurement has been performed. The probes for a transcription are the changed list-lemma module, `Top2752RecoveryDedup`, and `Alias29PortSignerScan` if it also adopts the shared module.
