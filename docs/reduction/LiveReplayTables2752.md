# RL-17. Skip and shared charges on the original D

Use the live-only versions of skip_of_unread and shared_of_unread
in PR 644 and the prefix price theorem in PR 641. Take any original
D covering the sign run at sk,m, and submission termination. Keep
the same keyed tree, mark and message trace as for the fresh bound.

For every k, level l and kap class c use a coordinate q(k,l,c) in D.
The following is the exact condition on q. For each table g at k
with kap = c and live = some l, its value in Query must equal
scanQuery(k,g). Assuming any witness live at the priced i,j,
FreshLiveScan2752 gives one fallback element of D. At each inhabited
live class choose a representative, using live_coordinate and
closed_at_limit to put its scan query in D. scanQuery_class makes
that choice independent of the representative. Use the fallback
elsewhere. If no table is live at the priced i,j, both sides of
the charge inequality are zero by the indicators. This argument
does not assume D nonempty.

At c witnessed by g, use entry and step gaps on live tables only.
live_update_iff at q(i,j,c) transfers to kap membership in both
directions by view_iff_kap with seedSeen_on_live. The same q
witnesses hashOf_mem at any live table of c. Use cut_hmark,
cut_hfs and cut_hb for the mark, history and start fee. The
pointwise skip estimate and next-level disjunction are exactly
installed_skip_step. Hence skip_of_unread gives the entire skip
inequality with no separate step, coverage-of-all-indices, or
selector premise.

For shared use hshared_s_prefix_price with τ = kap at each k,
the above q, b0C, markC and fsC. Its four transport equalities
are the same ones just proved and lower_supply gives CountedSupply
for each sample. For each live class and stratum take the remaining
tail data Next, N, A, f, v and Yout. Require the pass and fail
weighted inequalities on their own observed reach events, failure
value and endpoint bounds and the nonnegative backward estimate
at Y = slope s times z_max s plus intercept s. The resulting bound
is the stratum hypothesis of shared_of_unread with coefficient
sharedPrefixPrice s. With the stated nonnegativity, 6/5 comparison
and sheet scalar bound this gives the shared charge. The concrete
tail estimates, scalar allowances and the two live gaps are not
established here. Combine the skip and shared conclusions with the
keyed setup and fresh bounds to remove the independent setup, skip
and replay premises from the conditional mean price theorem.
