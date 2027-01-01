# Offset and point imports in FinalP

Continue [HistoryImports](HistoryImports2752.md) with the 22 names in
the replay. Use 07cc29e1e5 for all 11 clients. This version of
TopPoint36StoreLP uses ProductScalarStore2752. The older version on
main uses a different supplier. All 33 files on the chosen stack
match the frozen inputs byte for byte.

Apply the path contraction of HistoryImports to the entire set.
The joint choice matters. TopPoint36Comparison uses
witnessed_point2752_at92CellsS from TopPoint36Cells. Similarly,
TopPoint36CellsTrueLP uses witnessedOffAPinnedSTLP. In each pair
the user is itself removed. Deleting the supplier in isolation on
the strength of this argument would be invalid. In contrast,
JoinedOffsetAdd already imports every surviving endpoint reached
through JoinedOffset, so removing that edge requires no new imports.
Keep both ProductAssemblyStoreB and ProductAssemblyStoreC and the
scalar store at TopPoint36StoreUAV.

All removed names lie in the other FinalP row of ProductStatus.
The set is disjoint from the earlier mask removal by the starting
closure and from Product and Rank by name. Every removed vertex
is a nonroot. Expanding each direct entrance through that set
preserves the paths to every remaining vertex. The replay checks
exact set equality. A name scan found no surviving direct or
transitive use of the public declarations after removing comments.
This still needs elaboration of the clients and validation on the
combined roots. Keep the bypassed modules available for other users.

Run `python3 -I -B docs/reduction/scripts/OffsetImports2752.py DIR REPORT`
with the HistoryImports inputs. The twelve lines have SHA256
`dd41191bc3f93276755c6db74ca3f0233354c34d97994590057da997b9a8194b`.

The allocated 74,512 B foregone less 2,325 B of added imports leaves
a conditional 72,187 B saving with no change in theorem statements.
