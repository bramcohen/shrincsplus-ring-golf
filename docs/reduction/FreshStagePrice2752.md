# Concrete fresh bound from stage laws (RL-02)

Use FreshCutClasses2752 and FreshLiveFibers2752 on the same D, sk,
top, m, tree0 and mark0. Fix i and j, a live representative g and
width w. Put c = view g and k = kap g. Use q0C, b0C, markC and
fsC at k for q,b,mk,fs. Require StageTimes and the four success
predicates for these data, with the following fields.

* At any h in c, live at j, fresh at w, the scan end block count
  is at most the actual current fee at h plus one.
* The stopping implications hstop of hfresh_w_concrete, including
  the terminal cost at most 154 and no next live state on success.
* The four conditional inequalities hstage0 through hstage3 of
  that theorem, unchanged on c, q, mk, fs, j and w.

For coverage of earlier calls it suffices that all calls at the
cycle limit belong to D. Use calls_execute_mono for any earlier
prefix. On the hclass event, view_iff_kap with the representative's
live and SeedSeen hypotheses gives kap h = k. Now cut_hq, cut_hmark
and cut_hfs give exactly the first three equalities in hclass, in
reverse order of the two sides. The last inequality follows by
rewriting the scan bound using cut_hb. Apply hfresh_w_concrete
with those fields to obtain WidthBound. Apply FreshCut.hfresh at
the actual message trace, choosing these certificates only for
the live representatives and widths requested by that theorem.
This gives hfresh_of_stages with exactly the sheet15Flow fresh
conclusion. No uniform choice on a dead class is made.

The conclusion is conditional on the key tree, coverage of scans
and full execution calls, the two call gap predicates, live seed
visibility and the stated stage certificates. This assembly supplies
no new stage coupling estimates, setup, skip or replay law.
