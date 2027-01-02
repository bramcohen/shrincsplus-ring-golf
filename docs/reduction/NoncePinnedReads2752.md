# Constant owner reads for layer six (R.14.1)

Use the choice from ReaderPinnedOwnerReads2752. For any M and
f : OwnerInputs M define pinnedReads f by retaining start and higher
and setting both one and two to constant zero at every member and
every argument. Let p be this choice and let a = offerInputs input p.
For every pair v,t of members both p.one and p.two are equal at v,t,
as are a.one and a.two, by reduction. Neither withCarry nor the higher
update changes a read field. Therefore:

* Give cacheOffMask the data d and a, seed, start, higher and off
  agreements. Its last two arguments reduce to reflexivity.
* With W = winnerOrdered input d p hb Q, raw and seed agreement and
  agreement outside the winner mask suffice for equality of W.cache
  and W.quarterExam at v,t. Apply winnerCacheOffMask with the two
  reflexive equalities. This works in particular with d replaced by
  O = orderedData d a. In that case orderedData O a = O by reduction
  because the row projection and a are unchanged. This supplies the
  ordering equation needed when constructing winnerSpec on that base.
* At an arbitrary new hash g with off-mask agreement at t, set X to
  pointAt d p t. Its offer at h = ordinaryHash t is pointAt d a t
  by pointAt_offers, hence fits the compiled ordered menu by
  pointAt_fits. The table, requests and quarter predicate at g equal
  the old ones both for the frozen offered owner and for offers
  recomputed at g. Use pointCacheOffMask for the first and
  offersOffMask for the second with attachment to this menu and
  the ordinary packet formula, which holds by the definition of
  MenuSource.build. The original and recomputed reads stay zero.

These are existence choices of the owner before the cache and pool
are formed. For two distinct members, setting each read to the member
indicator of the first gives unequal values even after offerInputs.
Thus no such lemma applies to an arbitrary existing owner. The zeroes
are candidates and need not equal any physical hash reply.
