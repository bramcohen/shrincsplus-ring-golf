# Use canonical unreadness in the shared prefix price

The shared prefix price is already assembled in
`hshared_s_prefix_price` and `shared_tail_price`. The latter
takes the reached tail estimates and the fixed class data, and
the shared table theorem integrates over the class after
conditioning on its scan coordinate.

The only fact it needs from the two former image gaps is
unreadness at live tables. Formulate the condition directly
with the cut time used by `kap_update`. If the class has a
live witness (g_0), equality with its `kap` class transfers
the live status to any table in that class by `liveAt_class`.
The chosen query of the class is therefore that table's actual
scan coordinate by `OnLive`. Apply `kap_update` using live
unreadness and `hkey_of_tree`. This proves preservation of
membership under update. In the opposite direction, apply the
same argument at the updated table, which is now the live
member, restoring its original coordinate value. The two
updates compose to the original table.

For `treeF` and `markF`, the corresponding keyed functions
are exactly `treeK` and `markK`. At a live cut,
`Cuts.status_some` gives its time and a successful
`Cuts.cutAt` result. Substituting that result identifies
`Cuts.timeL` (used by `kap_update`) with `Cuts.time` (used
by `readAt`). Thus `canonical_hunread` discharges the
condition in the actual canonical shared table theorem.
For callers with a different tree and mark, the existing image
gap interface remains valid by applying `hunread_of_gaps`.

The resulting theorem bounds the canonical shared stratum with
the existing prefix price and the supplied reached tail
estimates. It closes the unread premise of the assembly. The
ordinary, exceptional, and failure moment estimates required
by `ReachedInputs` remain separate inputs.
