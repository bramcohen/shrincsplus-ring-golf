# A retained paid visit and its offered signature

Fix x : A5.Paid and a concrete Launch x d w, Front x d w y u z a b,
nextReady x d w .ht0 y u, Held a b s t, Roots height c s t,
OfferReads x s, Done x.caller s i (x.h (query s)), and i.x10 = 1.
The conclusion is Nonempty (Retained x d w z s i). This record
keeps an accepted digest A, a Prior x.p d i, and a single Opp o.

1. The scan is active, so x.i < 2^25. Its downward fuel x.n agrees
   with remFuel x.i by truncated subtraction. The entry is the initial
   signing state for x.sk and x.m, hence Loaded. By nonce_index the
   message query for salt x.entry x.h x.n equals the physical query at
   index 2^25 - (remFuel x.i + 1) = x.i. Its reply is x.a.
2. Apply selectPhys_some to x.selected. In pick, the failed good test
   and the unequal mark branch both give none. In the remaining branch
   A has value x.a, layout A has place x.p and its second projection
   is the mark of x.roots at its first projection. The profile is
   profileIndex A = profile x.p by the same two threshold tests.
3. Front.physicalOffer with these very states constructs the offer.
   Apply Front.actual before transporting its indices. Keep its two
   state equalities (call2 = w, ring = z), its source equation for
   every earlier sibling, and its uniqueness for every tail at s,i.
   Rewrite only the offer and uniqueness by the profile equality
   and x.r = salt x.entry x.h x.n. Neither changes the row x.rowIndex.
   Thus the offer, the query and the unique tail agree at precisely
   the indices needed by CapIssue.selected_of_joined.

This result does not supply Joined. Its wire for the remaining work
is the head of this offer attached to o.fields (profileIndex A).
A tally limit does not occur in this local result. In particular it
does not identify the older 15-ticket recursion with x.k (26 tickets).
